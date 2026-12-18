"""A live status panel for `taminator prove`: the lemma being worked on, cost, tokens and time,
and every ~2 minutes a short LLM-written note on where the proof effort is heading.

Log lines scroll above the panel; the panel is redrawn in place at the bottom of the terminal
(plain ANSI escapes). Without a terminal, only the log lines and the notes are printed.
"""
from __future__ import annotations

import os
import re
import shutil
import sys
import textwrap
import threading
import time
from dataclasses import dataclass, field
from typing import Optional

DEFAULT_SUMMARY_MODEL = "openai:gpt-5.4-mini"
SUMMARY_EVERY_S = 120
SPIN = "⠋⠙⠹⠸⠼⠴⠦⠧⠇⠏"
PRICE_TIER = 272_000        # input tokens above which requests cost more (as `LLMConfig.price_tier`)

RESET, BOLD, DIM = "\x1b[0m", "\x1b[1m", "\x1b[2m"
GREEN, YELLOW, RED, CYAN, MAGENTA = "\x1b[32m", "\x1b[33m", "\x1b[31m", "\x1b[36m", "\x1b[35m"
ANSI = re.compile(r"\x1b\[[0-9;]*[A-Za-z]")

SUMMARY_PROMPT = """\
You watch an LLM agent that proves a security-protocol lemma (from a Tamarin model) in Lean 4. \
From its recent activity, tell the human operator in at most 2 short sentences (under 45 words) \
where this is going: what the agent is trying now, whether it is making progress or going in \
circles, and what will likely come next. Be concrete (name the invariant, lemma or case it is \
working on) and plain; no preamble, no markdown."""


def clock(s: float) -> str:
    s = int(max(0, s))
    return f"{s // 3600}:{s // 60 % 60:02d}:{s % 60:02d}" if s >= 3600 else f"{s // 60}:{s % 60:02d}"


def kilo(n: int) -> str:
    return f"{n / 1e6:.1f}M" if n >= 1e6 else f"{n / 1e3:.0f}k" if n >= 1e3 else str(n)


def ago(s: float) -> str:
    return "just now" if s < 60 else f"{int(s // 60)} min ago"


@dataclass
class LemmaState:
    name: str
    status: str = "todo"        # todo | running | verified | falsified | unproved | cached | skipped
    start: float = 0.0
    end: float = 0.0
    cost: float = 0.0
    requests: int = 0
    tokens: tuple = (0, 0, 0)
    session: int = 1
    context: int = 0            # input tokens of the last request (the current context size)
    session_limit: int = 0      # context size at which a new session starts
    activity: str = ""
    activity_at: float = 0.0
    recent: list = field(default_factory=list)     # recent log lines, for the summarizer


class LiveStatus:
    def __init__(self, theory: str, model: str, lemmas: list[str], summary_model: Optional[str] = None,
                 out=None, log_file=None):
        self.out = out or sys.stdout
        self.log_file = log_file
        self.tty = self.out.isatty() and os.environ.get("TERM") != "dumb"
        self.theory, self.model = theory, model
        self.lemmas = {n: LemmaState(n) for n in lemmas}
        self.order = list(lemmas)
        self.current: Optional[str] = None
        self.deps = None
        self.start = time.time()
        self.done_cost = 0.0                # cost and tokens of finished lemmas
        self.done_tokens = (0, 0, 0)
        self.summary_model = summary_model
        self.summary, self.summary_at, self.summary_cost = "", 0.0, 0.0
        self.summary_busy = False
        self.last_summary_try = time.time()
        self.lock = threading.RLock()
        self.drawn = 0
        self.stop_event = threading.Event()
        self.thread: Optional[threading.Thread] = None

    # -- events from the prover --------------------------------------------------------------

    def __enter__(self):
        if self.tty:
            self.out.write("\x1b[?25l")         # hide the cursor
        self.thread = threading.Thread(target=self._tick, daemon=True)
        self.thread.start()
        return self

    def __exit__(self, *exc):
        self.stop_event.set()
        if self.thread:
            self.thread.join(1)
        with self.lock:
            if self.tty:
                self._erase()
                self.out.write("\n".join(self._panel(final=True)) + "\n\x1b[?25h")
                self.out.flush()

    def log(self, line: str):
        stamped = time.strftime("%H:%M:%S ") + line
        with self.lock:
            m = re.match(r"\[([^\]]+)\] (.*)", line)
            st = self.lemmas.get(m.group(1)) if m else None
            if st is not None:
                st.activity, st.activity_at = m.group(2), time.time()
                st.recent = (st.recent + [stamped])[-40:]
            body = RED + stamped[9:] + RESET if "WARNING" in line else stamped[9:]
            self._print(DIM + stamped[:9] + RESET + body if self.tty else stamped)
            if self.log_file:
                with open(self.log_file, "a") as f:
                    f.write(time.strftime("%F ") + stamped + "\n")

    def begin(self, name: str):
        with self.lock:
            st = self.lemmas[name]
            st.status, st.start = "running", time.time()
            self.current, self.deps = name, None
            self.summary, self.summary_at = "", 0.0
            self.last_summary_try = time.time()
            self._redraw()

    def progress(self, deps):
        with self.lock:
            st = self.lemmas.get(deps.lemma.name)
            if st is not None:
                st.cost, st.requests, st.tokens, st.session = deps.cost, deps.requests, deps.tokens, deps.session
                st.context = getattr(deps, "context", 0)
                st.session_limit = getattr(deps, "session_limit", 0)
            self.deps = deps

    def finish(self, name: str, status: str, verdict: Optional[str] = None):
        with self.lock:
            st = self.lemmas[name]
            st.status, st.end = (verdict if status == "cached" and verdict else status), time.time()
            if st.start:
                self.done_cost += st.cost
                self.done_tokens = tuple(a + b for a, b in zip(self.done_tokens, st.tokens))
            if self.current == name:
                self.current, self.deps = None, None
            self._redraw()

    # -- totals ------------------------------------------------------------------------------

    def total_cost(self) -> float:
        cur = self.lemmas[self.current].cost if self.current else 0.0
        return self.done_cost + cur + self.summary_cost

    def total_tokens(self) -> tuple:
        cur = self.lemmas[self.current].tokens if self.current else (0, 0, 0)
        return tuple(a + b for a, b in zip(self.done_tokens, cur))

    # -- drawing -----------------------------------------------------------------------------

    def _width(self) -> int:
        return max(40, shutil.get_terminal_size((100, 24)).columns - 1)

    def _fit(self, s: str, w: int) -> str:
        """Cut a line with colour codes to `w` visible characters."""
        out, n, i = [], 0, 0
        while i < len(s) and n < w:
            m = ANSI.match(s, i)
            if m:
                out.append(m.group()); i = m.end()
            else:
                out.append(s[i]); n += 1; i += 1
        return "".join(out) + RESET

    def _panel(self, final: bool = False) -> list[str]:
        w, now = self._width(), time.time()
        spin = SPIN[int(now * 8) % len(SPIN)]
        tin, tcached, tout = self.total_tokens()
        n_done = sum(s.status not in ("todo", "running") for s in self.lemmas.values())
        cached_pct = f" ({100 * tcached // tin}% cached)" if tin else ""
        lines = [DIM + "─" * w + RESET,
                 f" {BOLD}{self.theory}{RESET} {DIM}·{RESET} {n_done}/{len(self.order)} lemmas {DIM}·{RESET} "
                 f"{BOLD}${self.total_cost():.2f}{RESET} {DIM}·{RESET} {kilo(tin)} in{cached_pct}, {kilo(tout)} out "
                 f"{DIM}·{RESET} {clock(now - self.start)} {DIM}· {self.model}{RESET}"]
        if self.current and not final:
            st = self.lemmas[self.current]
            sess = f" · session {st.session}" if st.session > 1 else ""
            ctx = ""
            if st.context:
                def tier(n):        # red above the price tier: requests cost more
                    return f"{RED}{kilo(n)}{RESET}" if n > PRICE_TIER else kilo(n)
                ctx = f" · context {tier(st.context)}" + (f"/{tier(st.session_limit)}" if st.session_limit else "")
            lines.append(f" {CYAN}{spin}{RESET} {BOLD}{st.name}{RESET}  {st.requests} req · ${st.cost:.2f} · "
                         f"{clock(now - st.start)}{sess}{ctx}")
            if st.activity:
                lines.append(f"   {DIM}└{RESET} {st.activity} {DIM}({clock(now - st.activity_at)} ago){RESET}")
        marks = []
        for n in self.order:
            s = self.lemmas[n]
            if s.status in ("verified", "cached"):
                marks.append(f"{GREEN}✓{RESET} {n}")
            elif s.status == "falsified":
                marks.append(f"{YELLOW}✗{RESET} {n} {DIM}(attack){RESET}")
            elif s.status == "unproved":
                marks.append(f"{RED}?{RESET} {n}")
            elif s.status == "skipped":
                marks.append(f"{DIM}– {n}{RESET}")
        todo = [n for n in self.order if self.lemmas[n].status == "todo"]
        row = "   ".join(marks)
        if todo and not final:
            row += ("   " if row else "") + f"{DIM}next: " + ", ".join(todo[:3]) + \
                   (f" +{len(todo) - 3}" if len(todo) > 3 else "") + RESET
        if row:
            lines.append(" " + row)
        if self.summary and not final:
            head = f" {MAGENTA}✦{RESET} {DIM}{ago(now - self.summary_at)}:{RESET} "
            wrapped = textwrap.wrap(self.summary, w - 4)[:3]
            lines.append(head + wrapped[0])
            lines += ["   " + l for l in wrapped[1:]]
        elif self.summary_busy and not final:
            lines.append(f" {MAGENTA}✦{RESET} {DIM}summarizing where this is going…{RESET}")
        return [self._fit(l, w) for l in lines]

    def _erase(self):
        if self.drawn:
            self.out.write(f"\x1b[{self.drawn}F\x1b[J")
            self.drawn = 0

    def _redraw(self):
        if not self.tty:
            return
        with self.lock:
            lines = self._panel()
            self._erase()
            self.out.write("\n".join(lines) + "\n")
            self.out.flush()
            self.drawn = len(lines)

    def _print(self, line: str):
        with self.lock:
            if self.tty:
                self._erase()
                for l in line.splitlines() or [""]:
                    self.out.write(self._fit(l, self._width()) + "\n")
                self._redraw()
            else:
                self.out.write(line + "\n")
                self.out.flush()

    def _tick(self):
        while not self.stop_event.wait(0.15):
            if self.tty:
                self._redraw()
            self._maybe_summarize()

    # -- the summarizer ----------------------------------------------------------------------

    def _maybe_summarize(self):
        with self.lock:
            if (not self.summary_model or self.summary_busy or self.current is None or self.deps is None
                    or time.time() - self.last_summary_try < SUMMARY_EVERY_S):
                return
            self.summary_busy, self.last_summary_try = True, time.time()
            name, ctx = self.current, self._context()
        threading.Thread(target=self._summarize, args=(name, ctx), daemon=True).start()

    def _context(self) -> str:
        st, deps = self.lemmas[self.current], self.deps
        lemma = deps.lemma
        parts = [f"Lemma `{lemma.name}` ({lemma.quant}):\n{(lemma.src or '').strip()[:1500]}",
                 f"Running for {clock(time.time() - st.start)}, {st.requests} model requests, "
                 f"${st.cost:.2f}, session {st.session}."]
        parts.append("Recent events:\n" + "\n".join(st.recent[-25:]))
        parts.append("Recent agent messages and tool calls:\n" + recent_messages(deps.history))
        if self.summary:
            parts.append(f"Your previous note ({ago(time.time() - self.summary_at)}): {self.summary}")
        return "\n\n".join(parts)

    def _summarize(self, name: str, ctx: str):
        text, cost = "", 0.0
        try:
            from pydantic_ai import Agent
            from ..prover.agent import messages_cost
            r = Agent(self.summary_model, instructions=SUMMARY_PROMPT).run_sync(ctx)
            text, cost = " ".join(str(r.output).split()), messages_cost(r.all_messages())
        except Exception as e:
            text = f"(no summary: {type(e).__name__}: {str(e)[:120]})"
        with self.lock:
            self.summary_busy = False
            self.summary_cost += cost
            if self.current == name and text:
                self.summary, self.summary_at = text, time.time()
                self._on_summary(name, text)

    def _on_summary(self, name: str, text: str):
        if not self.tty:
            self.out.write(f"{time.strftime('%H:%M:%S')} ✦ {text}\n")
            self.out.flush()


def recent_messages(history, n: int = 14, each: int = 400) -> str:
    """The last messages of the conversation, one short line per part."""
    from pydantic_ai.messages import ModelRequest, ModelResponse, TextPart, ThinkingPart, ToolCallPart, ToolReturnPart
    lines = []
    for m in list(history or [])[-n:]:
        for p in getattr(m, "parts", []):
            if isinstance(m, ModelResponse) and isinstance(p, (TextPart, ThinkingPart)) and p.content.strip():
                kind = "thinking" if isinstance(p, ThinkingPart) else "says"
                lines.append(f"agent {kind}: {p.content.strip()[:each]}")
            elif isinstance(p, ToolCallPart):
                a = p.args_as_dict()
                key = a.get("name") or a.get("verdict") or ""
                body = a.get("statement") or a.get("tactics") or a.get("proof") or a.get("code") or a.get("plan") or ""
                lines.append(f"tool call {p.tool_name}({key}): {str(body).strip()[:each]}")
            elif isinstance(m, ModelRequest) and isinstance(p, ToolReturnPart):
                lines.append(f"  -> {str(p.content).strip()[:each // 2]}")
    return "\n".join(lines)[-8000:]
