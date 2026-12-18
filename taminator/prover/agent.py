"""The LLM prover agent (PydanticAI).

The agent gets one lemma at a time, decides whether it holds, and proves the
corresponding Lean theorem (`<L>_verified` or `<L>_falsified`). Every attempt is checked
by Lean through tools; the output validator rejects a verdict without an accepted proof.
"""
from __future__ import annotations

import asyncio
import json
import os
import time
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import Callable, Literal, Optional

os.environ.setdefault("PYDANTIC_AI_NO_BANNER", "1")
import yaml
from pydantic import BaseModel, Field
from pydantic_ai import Agent, ModelRetry, RunContext
from pydantic_ai.capabilities import AbstractCapability
from pydantic_ai.exceptions import (ModelAuthenticationError, ModelConnectionError, ModelContextWindowExceededError,
                                    ModelHTTPError, ModelNotFoundError, ModelRequestRejectedError,
                                    ModelSchemaTooComplexError)
from pydantic_ai.messages import (CachePoint, ModelRequest, ModelResponse, RetryFeedbackPart, ToolCallPart,
                                  ToolReturnPart, UserPromptPart)
from pydantic_ai.models import ModelRequestContext
from pydantic_ai.usage import UsageLimits

from ..trusted import leangen
from .obligations import Workspace, error_headline

SPEC = Path(__file__).resolve().with_name("prover.yaml")
LEAN_LIB = Path(__file__).resolve().parents[2] / "lean" / "TamarinLib"

DEFAULT_MODEL = "openai:gpt-6.2-sol"
PROVIDER_ENV = {"anthropic": "ANTHROPIC_API_KEY", "openai": "OPENAI_API_KEY", "openrouter": "OPENROUTER_API_KEY",
                "google-gla": "GEMINI_API_KEY"}



def resolve_model(model: Optional[str]) -> str:
    return model or os.environ.get("TAMINATOR_MODEL") or DEFAULT_MODEL


@dataclass
class LLMConfig:
    model: Optional[str] = None
    effort: Optional[str] = "high"
    request_limit: Optional[int] = None
    log: Callable[[str], None] = print
    budget_usd: Optional[float] = None      # per call of prove_lemma_with_llm
    deadline: Optional[float] = None        # time.time() deadline
    max_sessions: int = 10                   # sessions not ended by a rejected request
    max_blocks: int = 50                    # requests the provider may reject, per lemma
    shorten: bool = True                    # older tool calls and results sent in short form
    keep_full: int = 6                      # the last messages sent in full
    shorten_at: int = 200_000               # prompt tokens at which older messages are shortened
    session_room: int = 100_000             # a new session starts above max(task prompt + this, price_tier)
    price_tier: int = 272_000               # input tokens above which requests are billed at a higher price
    progress: Optional[Callable[["Deps"], None]] = None     # called after every step of the run


def model_text() -> str:
    """The Lean files shown to the agent verbatim."""
    parts = []
    for name, what in [("Core/Term", "trusted"), ("Core/Rules", "trusted"),
                       ("Core/Formula", "trusted"), ("Core/Theory", "trusted"),
                       ("Helpers/TermLemmas", "proved helper library"),
                       ("Helpers/Equational", "proved helper library"),
                       ("Helpers/Lemmas", "proved helper library")]:
        src = (LEAN_LIB / f"{name}.lean").read_text()
        parts.append(f"### TamarinLib/{name}.lean ({what})\n```lean\n{src.strip()}\n```")
    return "\n\n".join(parts)


_PRICES = None


def start_price_updates() -> None:
    """Use genai-prices' latest price data (fetched from its repository, refreshed hourly), so
    that models newer than the installed package are priced; the bundled data otherwise."""
    global _PRICES
    if _PRICES is not None:
        return
    from genai_prices import UpdatePrices
    _PRICES = UpdatePrices()
    try:
        _PRICES.start(wait=10)
    except Exception:
        pass


def load_agent(cfg: LLMConfig, **kw) -> Agent:
    start_price_updates()
    spec = yaml.safe_load(SPEC.read_text())
    spec["instructions"] = spec["instructions"] + "\n\n## The Lean model\n\n" + model_text()
    settings = dict(spec.get("model_settings") or {})
    settings.setdefault("timeout", 1800)       # seconds per request: high-effort calls can be long
    spec.pop("model", None)
    if cfg.model is not None and not isinstance(cfg.model, str):
        spec["model_settings"] = {}
        return Agent.from_spec(spec, model=cfg.model, **kw)
    model = resolve_model(cfg.model)
    prov = model.split(":", 1)[0]
    if cfg.effort:
        if prov.startswith("openai"):
            settings["openai_reasoning_effort"] = cfg.effort
        elif prov == "anthropic":
            settings["anthropic_thinking"] = {"type": "adaptive"}
            settings["anthropic_effort"] = cfg.effort
        elif prov == "openrouter":
            settings["openrouter_reasoning"] = {"effort": cfg.effort}
    if prov == "openrouter":
        settings["openrouter_provider"] = {"only": ["fireworks"], "ignore": ["fireworks/spot", "fireworks/us"],
                                           "allow_fallbacks": False, "zdr": True}
    spec["model_settings"] = settings
    return Agent.from_spec(spec, model=model, **kw)


OMITTED = {"prove_lemma": "(omitted; get_proof / failed_attempts)", "check": "(omitted; failed_attempts)",
           "define": "(omitted; get_proof)"}
SHORT_RESULTS = ("scratch", "goals", "search_lemmas", "get_proof", "failed_attempts")


def _short_call(p: ToolCallPart) -> ToolCallPart:
    a = p.args_as_dict()
    if p.tool_name == "prove_lemma":
        a = {"name": a.get("name", ""), "statement": a.get("statement", ""), "proof": OMITTED["prove_lemma"]}
    elif p.tool_name == "check":
        a = {"verdict": a.get("verdict", ""), "proof": OMITTED["check"], "aux": ""}
    elif p.tool_name == "define":
        heads = [l for l in str(a.get("code", "")).splitlines()
                 if l.lstrip().startswith(("def ", "abbrev ", "structure ", "inductive ", "noncomputable ",
                                           "instance ", "class "))]
        a = {"code": "\n".join(heads + [OMITTED["define"]])}
    else:
        return p
    return replace(p, args=a)


def _short_return(p: ToolReturnPart) -> ToolReturnPart:
    c = str(p.content)
    if p.tool_name in ("prove_lemma", "check", "define"):
        if c.startswith(("LEMMA ADDED", "PROOF ACCEPTED", "DEFINITIONS ADDED")) or len(c) <= 300:
            return p
        return replace(p, content=f"{error_headline(c)}\n(full error: failed_attempts)")
    if p.tool_name in SHORT_RESULTS and len(c) > 300:
        return replace(p, content=c[:300] + "\n... (shortened)")
    return p


def _batch_cut(messages: list, keep_full: int, shorten_at: int) -> int:
    """How many leading messages are sent in short form. The cut moves to all but the last
    `keep_full` messages when a prompt exceeds `shorten_at` tokens and has grown by a tenth of
    `shorten_at` since the cut last moved; in between, the prompt cache stays valid."""
    cut, base, move = 0, 0, False
    for i in [i for i, m in enumerate(messages) if isinstance(m, ModelResponse)] + [len(messages)]:
        if move:
            cut, base, move = max(cut, i - keep_full), None, False
        if i < len(messages):
            n = messages[i].usage.input_tokens
            base = n if base is None else base
            move = n > shorten_at and n - base >= shorten_at // 10
    return cut


def shorten_messages(messages: list, keep_full: int, shorten_at: int) -> list:
    """The messages as sent to the model: older tool calls and results in short form, in batches
    (`_batch_cut`). A message's short form depends only on the message itself."""
    cut = _batch_cut(messages, keep_full, shorten_at)
    out = []
    for m in messages[:cut]:
        if isinstance(m, ModelResponse):
            m = replace(m, parts=[_short_call(p) if isinstance(p, ToolCallPart) else p for p in m.parts])
        elif isinstance(m, ModelRequest):
            m = replace(m, parts=[_short_return(p) if isinstance(p, ToolReturnPart) else p for p in m.parts])
        out.append(m)
    return out + list(messages[cut:])


@dataclass
class ShortenHistory(AbstractCapability):
    keep_full: int = 6
    shorten_at: int = 200_000

    async def before_model_request(self, ctx: RunContext, request_context: ModelRequestContext):
        request_context.messages = shorten_messages(request_context.messages, self.keep_full, self.shorten_at)
        return request_context

    @classmethod
    def get_serialization_name(cls) -> str | None:
        return None


TASK_SPLIT = "Lemma to decide:"


def _with_breakpoints(p):
    if not isinstance(p, UserPromptPart) or not isinstance(p.content, str):
        return p
    head, sep, tail = p.content.partition(TASK_SPLIT)
    return replace(p, content=[head, CachePoint(), sep + tail, CachePoint()] if sep else [p.content, CachePoint()])


def mark_breakpoints(messages: list) -> list:
    return [replace(messages[0], parts=[_with_breakpoints(p) for p in messages[0].parts]), *messages[1:]]


@dataclass
class CacheBreakpoints(AbstractCapability):
    """Sends the task prompt with cache breakpoints to models that support explicit ones."""

    async def before_model_request(self, ctx: RunContext, request_context: ModelRequestContext):
        if request_context.model.profile.get("openai_supports_prompt_cache_breakpoints"):
            request_context.messages = mark_breakpoints(request_context.messages)
        return request_context

    @classmethod
    def get_serialization_name(cls) -> str | None:
        return None


TEXT_ONLY = ("A reply without a tool call does not move the proof forward and wastes time and money. "
             "Please continue with a tool call (`prove_lemma`, `define`, `check`, `scratch` or `goals`).")


def _text_only(p) -> bool:
    """pydantic-ai's feedback on a reply that is text (not valid output) or empty."""
    return isinstance(p, RetryFeedbackPart) and p.retry.cause in ("validation_error", "no_output")


def strong_retries(messages: list) -> list:
    """The messages with pydantic-ai's feedback on a reply without a tool call replaced by
    `TEXT_ONLY` (in every request, so that the prompt cache stays valid)."""
    def fix(m):
        if not isinstance(m, ModelRequest) or not any(_text_only(p) for p in m.parts):
            return m
        return replace(m, parts=[replace(p, content=TEXT_ONLY, retry=replace(p.retry, cause="model_retry"))
                                 if _text_only(p) else p for p in m.parts])
    return [fix(m) for m in messages]


@dataclass
class StrongRetries(AbstractCapability):
    """Answers a reply without a tool call with `TEXT_ONLY`."""

    async def before_model_request(self, ctx: RunContext, request_context: ModelRequestContext):
        request_context.messages = strong_retries(request_context.messages)
        return request_context

    @classmethod
    def get_serialization_name(cls) -> str | None:
        return None


class Verdict(BaseModel):
    verdict: Literal["verified", "falsified"] = Field(
        description="the verdict whose theorem was accepted by `check`")
    summary: str = Field(description="short explanation of the proof")


@dataclass
class Deps:
    ws: Workspace
    lemma: object
    log: Callable[[str], None] = print
    attempts: int = 0
    accepted: dict = field(default_factory=dict)       # verdict -> (proof, aux)
    cost: float = 0.0
    requests: int = 0
    verdict: str = "unproved"
    summary: str = ""
    last_goals: Optional[tuple] = None
    history: list = field(default_factory=list)
    last_check: Optional[tuple] = None                 # (verdict, proof, aux, Lean's answer)
    cost_before: float = 0.0                           # cost of earlier sessions
    requests_before: int = 0
    price_per_token: float = 0.0                       # uncached input price estimate (USD)
    session: int = 1
    tokens: tuple = (0, 0, 0)                          # (input, cached input, output), all sessions
    tokens_before: tuple = (0, 0, 0)
    blocks: int = 0                                    # requests rejected by the provider
    retries: int = 0                                   # requests resent after an error
    calls: dict = field(default_factory=dict)          # (tool, arguments, library size) -> (reply, result), per session
    progress_reply: int = 0                            # the reply (in the session) of the last progress
    session_start: float = 0.0                         # when the session started
    history_file: Optional[Path] = None                # where the session's conversation is saved
    saved_at: int = 0                                  # replies when it was last saved
    context: int = 0                                   # input tokens of the session's last request
    prompt_tokens: int = 0                             # input tokens of the session's first request (the prompt)
    session_limit: int = 0                             # context size at which a new session starts
    attempts_from: int = 0                             # submissions saved before this lemma started


def prove_lemma_with_llm(ws: Workspace, lemma, cfg: LLMConfig) -> Deps:
    agent = load_agent(cfg, deps_type=Deps, output_type=Verdict,
                       capabilities=[StrongRetries(), CacheBreakpoints(), *([ShortenHistory(cfg.keep_full, cfg.shorten_at)]
                                                           if cfg.shorten else [])])
    name = lemma.name

    def _verdict(v: str) -> str:
        v = v.strip().lower()
        if v not in ("verified", "falsified"):
            raise ModelRetry("verdict must be `verified` or `falsified`")
        return v

    def tracked(ctx: RunContext[Deps], tool: str, args: dict, run: Callable[[], str]) -> str:
        """Runs a tool call, unless it repeats an earlier call of the session (with the same
        library). Only a call that adds a library entry is progress."""
        d = ctx.deps
        n = _replies(ctx.messages)
        key = (tool, json.dumps(args, sort_keys=True, default=str), len(d.ws.library))
        if key in d.calls:
            k, res = d.calls[key]
            d.log(f"[{name}] repeated {tool} call rejected")
            return REPEATED.format(k=n - k, result=res[:1500])
        size = len(d.ws.library)
        res = run()
        d.calls[key] = (n, res)
        if len(d.ws.library) > size:
            d.progress_reply = n
        return res

    @agent.tool
    def goals(ctx: RunContext[Deps], verdict: str, tactics: str = "", aux: str = "") -> str:
        """Run `tactics` (may be empty) on the candidate theorem for `verdict` (verified /
        falsified) and show the remaining goals. `aux`: auxiliary Lean commands placed before."""
        v = _verdict(verdict)

        def run():
            ctx.deps.log(f"[{name}] inspecting goals ({v})")
            return ws.goals(lemma, v, tactics, aux)
        return tracked(ctx, "goals", {"v": v, "tactics": tactics.strip(), "aux": aux.strip()}, run)

    @agent.tool
    def check(ctx: RunContext[Deps], verdict: str, proof: str, aux: str = "") -> str:
        """Check a complete tactic proof (the text after `by`) of the candidate theorem for
        `verdict` (verified / falsified). `aux`: auxiliary Lean definitions and lemmas placed
        right before the theorem. An accepted proof is recorded."""
        v = _verdict(verdict)

        def run():
            ctx.deps.attempts += 1
            ctx.deps.log(f"[{name}] checking proof attempt {ctx.deps.attempts} ({v})")
            ok, msg = ws.check(lemma, v, proof, aux)
            ctx.deps.last_check = (v, proof, aux, msg)
            if ok:
                ctx.deps.accepted[v] = (proof, aux)
                ctx.deps.log(f"[{name}] PROOF ACCEPTED: {v}")
                return f"PROOF ACCEPTED: `{leangen.theorem_name(lemma, v)}` is proved. Answer with verdict `{v}`."
            return msg
        return tracked(ctx, "check", {"v": v, "proof": proof.strip(), "aux": aux.strip()}, run)

    @agent.tool
    def prove_lemma(ctx: RunContext[Deps], name: str, statement: str, proof: str) -> str:
        """Prove an auxiliary lemma `theorem name : statement := by proof` and add it to the
        theory's lemma library (available by name in all later checks and lemmas). It may
        use the theory's definitions (`thy`, `rule_*`, ...) and earlier library lemmas."""
        def run():
            ctx.deps.log(f"[{lemma.name}] proving library lemma {name}")
            msg = ws.add_library_lemma(name, statement, proof, lemma=lemma.name)
            if msg.startswith("LEMMA ADDED"):
                ctx.deps.log(f"[{lemma.name}] library lemma {name} added")
            return msg
        return tracked(ctx, "prove_lemma", {"name": name, "statement": statement, "proof": proof}, run)

    @agent.tool
    def define(ctx: RunContext[Deps], code: str) -> str:
        """Add Lean definitions (`def`, `abbrev`, `structure`, `inductive`; several at once
        are fine) to the theory's library, e.g. invariants, predicates, models. They are
        shown in full in later tasks and usable by name in all later checks."""
        def run():
            ctx.deps.log(f"[{lemma.name}] adding library definitions")
            msg = ws.add_library_definition(code, lemma=lemma.name)
            if msg.startswith("DEFINITIONS ADDED"):
                ctx.deps.log(f"[{lemma.name}] library definitions added: {msg.split('`')[1]}")
            return msg
        return tracked(ctx, "define", {"code": code}, run)

    @agent.tool
    def search_lemmas(ctx: RunContext[Deps], queries: list[str]) -> str:
        """Look up library entries: each query is an exact lemma/definition name (returns that
        entry) or keywords (returns all entries whose name or statement contains them). Pass
        all the names you need at once."""
        def run():
            ctx.deps.log(f"[{name}] searching the library: {', '.join(map(str, queries))[:150]}")
            return ws.search_library_many(queries)
        return tracked(ctx, "search_lemmas", {"queries": queries}, run)

    @agent.tool
    def get_proof(ctx: RunContext[Deps], names: list[str]) -> str:
        """The full source of library entries (a lemma with its proof, or definitions) or of
        proved main theorems (`L_verified` or `L_falsified`). Pass all the names you need at once."""
        def run():
            ctx.deps.log(f"[{name}] reading proofs: {', '.join(map(str, names))[:150]}")
            return ws.get_proofs(names)
        return tracked(ctx, "get_proof", {"names": names}, run)

    @agent.tool
    def failed_attempts(ctx: RunContext[Deps], name: str, attempt: Optional[int] = None) -> str:
        """Earlier rejected submissions for `name` (a library lemma, a definition, or a
        candidate theorem such as `L_verified`), from any session or run on this theory: one
        line each, latest first (number, kind, first error), then the latest attempt in full.
        `attempt=N` shows attempt N in full."""
        def run():
            ctx.deps.log(f"[{lemma.name}] reading failed attempts for {name}")
            return ws.failed_attempts(name, attempt)
        return tracked(ctx, "failed_attempts", {"name": name, "attempt": attempt}, run)

    @agent.tool
    def scratch(ctx: RunContext[Deps], code: str) -> str:
        """Run Lean commands (e.g. `example : ... := by ...`, `#check`, `#reduce`) after the
        theory and the lemma library and return Lean's messages."""
        def run():
            ctx.deps.log(f"[{lemma.name}] scratch Lean run")
            return ws.scratch(code)
        return tracked(ctx, "scratch", {"code": code.strip()}, run)

    @agent.output_validator
    def validate(ctx: RunContext[Deps], out: Verdict) -> Verdict:
        if out.verdict not in ctx.deps.accepted:
            raise ModelRetry(f"No proof of `{leangen.theorem_name(lemma, out.verdict)}` has been accepted "
                             "yet, so this answer cannot be accepted. Continue with the next step: "
                             "prove the next small lemma (an invariant, a case, or a step of a trace).")
        return out

    deps = Deps(ws, lemma, cfg.log, attempts_from=ws.attempt_count())
    cfg.log(f"[{name}] starting the prover ({cfg.model if cfg.model and not isinstance(cfg.model, str) else resolve_model(cfg.model)})")
    blocked = 0
    while True:
        prompt = ws.task_prompt(lemma) + _handoff(deps)
        deps.calls, deps.progress_reply, deps.session_start = {}, 0, time.time()
        deps.saved_at, deps.context = 0, 0
        deps.prompt_tokens = deps.session_limit = 0
        deps.history_file = _history_file(ws, name)
        try:
            asyncio.run(_run(agent, prompt, deps, cfg))
            break
        except (ContextFull, RequestRejected, Stalled) as e:
            _save_history(deps.history_file, deps.history)
            deps.cost_before, deps.requests_before = deps.cost, deps.requests
            deps.tokens_before = deps.tokens
            deps.history, deps.last_goals = [], None
            blocked += isinstance(e, RequestRejected)
            if deps.blocks >= cfg.max_blocks or deps.session - blocked >= cfg.max_sessions:
                deps.summary = (f"agent stopped: {deps.blocks} requests rejected by the provider"
                                if deps.blocks >= cfg.max_blocks else f"agent stopped: {cfg.max_sessions} sessions used")
                deps.verdict = next(iter(deps.accepted), "unproved")
                return deps
            deps.session += 1
            cfg.log(f"[{name}] {e}; starting session {deps.session} (library, last check and rejected submissions carry over)")
        except Exception as e:
            deps.summary = f"agent stopped: {type(e).__name__}: {str(e)[:300]}"
            deps.verdict = next(iter(deps.accepted), "unproved")
            break
    _save_history(deps.history_file, deps.history)
    return deps


def _handoff(deps: Deps) -> str:
    """What a new session learns from the previous ones (besides the library)."""
    if deps.session == 1:
        return ""
    parts = [f"\n## Continuing (session {deps.session})\n"
             "Earlier sessions on this lemma have ended. All library entries they added are listed above."]
    if deps.last_check:
        v, proof, aux, msg = deps.last_check
        parts.append(f"Your last `check` attempt ({v}):\n```lean\n{aux.strip()}\n-- proof:\n{proof.strip()}\n```\n"
                     f"Lean's answer (truncated):\n```\n{msg[:5000]}\n```")
    rejected = deps.ws.rejected_since(deps.attempts_from)
    if rejected:
        parts.append("Submissions rejected in earlier sessions (see `failed_attempts`): "
                     + ", ".join(f"`{n}` ({k})" for n, k in rejected[:30]))
    return "\n\n".join(parts) + "\n"


def _history_file(ws: Workspace, name: str) -> Path:
    """Where a session's conversation is kept: `history/<lemma>_<start time>.json`."""
    return ws.dir / "history" / f"{name}_{time.strftime('%Y%m%d-%H%M%S')}.json"


def _save_history(path: Optional[Path], msgs) -> None:
    """Keep the conversation for later inspection (overwrites the session's file)."""
    if not msgs or path is None:
        return
    try:
        from pydantic_ai.messages import ModelMessagesTypeAdapter
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(ModelMessagesTypeAdapter.dump_json(msgs, indent=1))
    except Exception:
        pass


def _input_tokens(resp) -> int:
    try:
        return int(resp.usage.input_tokens or 0)
    except Exception:
        return 0


def _tokens(messages) -> tuple:
    """(input, cached input, output) tokens of the model responses."""
    i = c = o = 0
    for m in messages:
        u = getattr(m, "usage", None) if isinstance(m, ModelResponse) else None
        if u is not None:
            i, c, o = i + (u.input_tokens or 0), c + (u.cache_read_tokens or 0), o + (u.output_tokens or 0)
    return i, c, o


def messages_cost(messages) -> float:
    from pydantic_ai.messages import ModelResponse
    total = 0.0
    for m in messages:
        if isinstance(m, ModelResponse):
            try:
                total += float(m.cost().total_price)
            except Exception:
                pass
    return total


class BudgetExceeded(Exception):
    pass


class ContextFull(Exception):
    pass


class RequestRejected(Exception):
    pass


class Stalled(Exception):
    pass


class PromptTooLarge(Exception):
    """The task prompt alone exceeds the model's context window."""


STALL_REPLIES = 20          # replies without progress before the session is ended
SESSION_SECONDS = 9000      # seconds before a session is ended
STALL_CALLS = 10            # tool calls in a row without a Lean tool before the session is ended
LEAN_TOOLS = {"goals", "check", "scratch", "prove_lemma", "define"}
SAVE_EVERY = 20             # replies between saves of the conversation
REPEATED = ("REJECTED: identical to your call {k} replies ago, which returned:\n{result}\n"
            "The result would be the same, and repeating calls wastes time and money. Please change the "
            "input or try a different step.")


def _replies(messages) -> int:
    return sum(isinstance(m, ModelResponse) for m in messages)


def _calls_without_lean(resps: list) -> int:
    """Tool calls since the last one that ran Lean."""
    n = 0
    for p in (p for r in reversed(resps) for p in reversed(r.parts) if isinstance(p, ToolCallPart)):
        if p.tool_name in LEAN_TOOLS:
            break
        n += 1
    return n


MAX_RESUMES = 100
RETRY_WAIT_S = 60
BLOCK_RESENDS = 2
BLOCK_WAIT_S = 10


def _retriable(e: Exception) -> bool:
    """Transport failures and server-side errors: worth resending the same conversation."""
    if isinstance(e, ModelConnectionError):
        return True
    return isinstance(e, ModelHTTPError) and (e.status_code >= 500 or e.status_code == 429)


def _rejected(e: Exception) -> bool:
    """The provider refused the request (e.g. its content filter): start a new session."""
    return isinstance(e, ModelRequestRejectedError) and not isinstance(
        e, (ModelAuthenticationError, ModelContextWindowExceededError, ModelNotFoundError, ModelSchemaTooComplexError))


async def _run(agent, prompt, deps: Deps, cfg: LLMConfig):
    """Run the agent node by node, enforcing the cost budget and the deadline. After a
    transport failure, a server error or a rejected request, resume from the conversation so far."""
    from pydantic_ai.messages import ModelResponse
    history = None          # messages of the interrupted attempt

    async def go():
        nonlocal history
        async with agent.iter(prompt if history is None else None, deps=deps, message_history=history,
                              usage_limits=UsageLimits(request_limit=cfg.request_limit)) as run:
            async for _node in run:
                msgs = run.all_messages()
                history = msgs
                deps.history = msgs
                deps.cost = deps.cost_before + messages_cost(msgs)
                deps.requests = deps.requests_before + sum(isinstance(m, ModelResponse) for m in msgs)
                deps.tokens = tuple(a + b for a, b in zip(deps.tokens_before, _tokens(msgs)))
                resps = [m for m in msgs if isinstance(m, ModelResponse)]
                last_in = _input_tokens(resps[-1]) if resps else 0
                deps.context = last_in
                if resps and not deps.prompt_tokens and _input_tokens(resps[0]):
                    deps.prompt_tokens = _input_tokens(resps[0])
                    deps.session_limit = max(deps.prompt_tokens + cfg.session_room, cfg.price_tier)
                    if deps.session_limit > cfg.price_tier:
                        cfg.log(f"[{deps.lemma.name}] WARNING: the task prompt is {deps.prompt_tokens // 1000}k tokens: "
                                f"this session may grow to {deps.session_limit // 1000}k, beyond the "
                                f"{cfg.price_tier // 1000}k tokens above which requests cost more")
                if cfg.progress is not None:
                    try:
                        cfg.progress(deps)
                    except Exception:
                        pass
                if resps and not deps.price_per_token and last_in:
                    # the first request of a run is mostly uncached: a conservative price estimate
                    deps.price_per_token = messages_cost(resps[:1]) / last_in
                if cfg.budget_usd is not None and deps.cost >= cfg.budget_usd:
                    raise BudgetExceeded(f"cost ${deps.cost:.3f} reached the budget ${cfg.budget_usd:.3f}")
                # stop before a request that could overshoot the budget (if its cache misses)
                if cfg.budget_usd is not None and deps.cost + 1.1 * last_in * deps.price_per_token >= cfg.budget_usd:
                    raise BudgetExceeded(f"cost ${deps.cost:.3f}: the next request (~{last_in} input tokens) "
                                         f"could exceed the budget ${cfg.budget_usd:.3f}")
                if len(resps) - deps.saved_at >= SAVE_EVERY:
                    deps.saved_at = len(resps)
                    _save_history(deps.history_file, msgs)
                # the tools of the last response have run (their effects are recorded)
                if type(_node).__name__ == "ModelRequestNode":
                    if deps.session_limit and last_in > deps.session_limit:
                        raise ContextFull(f"context reached {last_in // 1000}k tokens "
                                          f"(limit {deps.session_limit // 1000}k)")
                    if len(resps) - deps.progress_reply >= STALL_REPLIES:
                        raise Stalled(f"stalled: {len(resps) - deps.progress_reply} replies without progress")
                    if time.time() - deps.session_start >= SESSION_SECONDS:
                        raise Stalled(f"session lasted {int(time.time() - deps.session_start) // 60} min")
                    if _calls_without_lean(resps) >= STALL_CALLS:
                        raise Stalled(f"stalled: {STALL_CALLS} tool calls in a row without a Lean run")
                if cfg.deadline is not None and time.time() >= cfg.deadline:
                    raise BudgetExceeded("time limit reached")
            deps.verdict = run.result.output.verdict
            deps.summary = run.result.output.summary

    resends, blocked_at = 0, None
    for attempt in range(MAX_RESUMES + 1):
        timeout = None if cfg.deadline is None else max(1.0, cfg.deadline - time.time())
        try:
            await asyncio.wait_for(go(), timeout)
            return
        except asyncio.TimeoutError:
            raise BudgetExceeded("time limit reached (during a model call)")
        except Exception as e:
            if isinstance(e, ModelContextWindowExceededError):
                if not any(isinstance(m, ModelResponse) for m in history or []):
                    raise PromptTooLarge(f"the task prompt alone exceeds the model's context window ({e})") from e
                raise ContextFull(f"context window exceeded ({str(e)[:160]})") from e
            rejected = _rejected(e)
            if not rejected and (not _retriable(e) or attempt == MAX_RESUMES or history is None):
                raise
            while history and not isinstance(history[-1], ModelRequest):
                history = history[:-1]
            if rejected:
                deps.blocks += 1
                resends = resends + 1 if len(history or []) == blocked_at else 1
                blocked_at = len(history or [])
                if resends > BLOCK_RESENDS or deps.blocks >= cfg.max_blocks or attempt == MAX_RESUMES:
                    raise RequestRejected(f"request rejected by the provider ({str(e)[:160]})") from e
                history = history or None
                cfg.log(f"[{deps.lemma.name}] request rejected by the provider; "
                        f"resending it in {BLOCK_WAIT_S} s ({resends}/{BLOCK_RESENDS})")
                await asyncio.sleep(BLOCK_WAIT_S)
                continue
            deps.retries += 1
            cfg.log(f"[{deps.lemma.name}] model request failed ({type(e).__name__}); "
                    f"resuming the conversation in {RETRY_WAIT_S} s ({attempt + 1}/{MAX_RESUMES})")
            await asyncio.sleep(RETRY_WAIT_S)
