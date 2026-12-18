# TRUSTED: part of Taminator's trusted code base.
"""Running Lean on generated files, and filtering LLM-written Lean."""
from __future__ import annotations

import hashlib
import json
import os
import re
import signal
import subprocess
from dataclasses import dataclass, field
from pathlib import Path

LEAN_DIR = Path(os.environ.get("TAMINATOR_LEAN_DIR", Path(__file__).resolve().parents[2] / "lean"))

_MSG = re.compile(r"^(?P<file>[^\n:]+\.lean):(?P<line>\d+):(?P<col>\d+): (?P<sev>error|warning|info)(?:\([^)]*\))?: ?",
                  re.MULTILINE)

AXIOMS_OK = {"propext", "Classical.choice", "Quot.sound"}

# Lean that LLM-written text may not contain: unsoundness escapes, metaprogramming
# (which can run arbitrary code at elaboration time), and scope manipulation.
FORBIDDEN = [
    (r"\bsorry\b", "sorry"), (r"\badmit\b", "admit"), (r"\baxiom\b", "axiom"),
    (r"\bnative_decide\b", "native_decide"), (r"\bdecide\s*\+\s*native", "native decide"),
    (r"#eval\b", "#eval"), (r"#exit\b", "#exit"), (r"#print\b", "#print"),
    (r"\brun_cmd\b|\brun_tac\b|\brun_elab\b|\brun_meta\b", "run_*"),
    (r"\belab\b|\belab_rules\b|\bmacro\b|\bmacro_rules\b|\bsyntax\b|\bdeclare_syntax_cat\b", "metaprogramming"),
    (r"\bnotation\b|\binfixl?r?\b|\bprefix\b|\bpostfix\b", "notation"),
    (r"\bsimproc\b|\bdsimproc\b|\bMetaM\b|\bTacticM\b|\bCoreM\b|\bTermElabM\b|\bCommandElabM\b", "metaprogramming"),
    (r"\bimport\b", "import"), (r"\bunsafe\b", "unsafe"), (r"implemented_by|\bextern\b", "implemented_by/extern"),
    (r"\bopaque\b", "opaque"), (r"\binitialize\b|\bbuiltin_initialize\b", "initialize"),
    (r"\bIO\b", "IO"), (r"\bLean\.", "Lean internals"), (r"\bopen\s+Lean\b", "open Lean"),
    (r"^\s*(namespace|section|end)\b", "namespace/section/end"),
    (r"set_option\s+(?!maxHeartbeats\b|maxRecDepth\b)", "set_option (only maxHeartbeats/maxRecDepth)"),
    (r"\bdebug\.", "debug options"), (r"\bmeta\b", "meta"),
]


def forbidden(text: str) -> str | None:
    for pat, what in FORBIDDEN:
        if re.search(pat, text, re.MULTILINE):
            return what
    return None


@dataclass
class LeanMsg:
    line: int           # 0 for our own messages (timeout, out of memory)
    col: int
    severity: str
    text: str


@dataclass
class LeanResult:
    ok: bool
    messages: list = field(default_factory=list)
    output: str = ""
    timeout: bool = False

    @property
    def errors(self):
        return [m for m in self.messages if m.severity == "error"]


def parse_json_messages(out: str):
    """The messages of `lean --json`: one JSON object per line, info messages (`#check`,
    `#reduce`) included; other lines become messages without a position."""
    msgs = []
    for line in out.splitlines():
        try:
            d = json.loads(line)
            sev = {"information": "info"}.get(d["severity"], d["severity"])
            msgs.append(LeanMsg(d["pos"]["line"], d["pos"]["column"], sev, d["data"].strip()))
        except (ValueError, KeyError, TypeError):
            if line.strip():
                msgs.append(LeanMsg(0, 0, "info", line.strip()))
    return msgs


def parse_messages(out: str):
    msgs = []
    ms = list(_MSG.finditer(out))
    for k, m in enumerate(ms):
        end = ms[k + 1].start() if k + 1 < len(ms) else len(out)
        msgs.append(LeanMsg(int(m.group("line")), int(m.group("col")), m.group("sev"), out[m.end():end].strip()))
    return msgs


class LeanSetupError(Exception):
    pass


_BUILT: set = set()


def ensure_library(modules=("TamarinLib",)):
    """Build the given Lean modules."""
    todo = [m for m in modules if m not in _BUILT]
    if not todo:
        return
    if not (LEAN_DIR / ".lake" / "packages" / "mathlib" / ".lake" / "build").is_dir():
        # fetch the prebuilt Mathlib oleans instead of compiling Mathlib
        subprocess.run(["lake", "exe", "cache", "get"], cwd=LEAN_DIR, capture_output=True, text=True,
                       timeout=3600)
    p = subprocess.run(["lake", "build", *todo], cwd=LEAN_DIR, capture_output=True, text=True, timeout=1800)
    if p.returncode != 0:
        raise LeanSetupError("building the Taminator Lean library failed:\n" + (p.stdout + p.stderr)[-3000:])
    _BUILT.update(todo)


def kill_group(proc) -> None:
    """Kills a process started with `start_new_session=True`, with its children."""
    try:
        os.killpg(proc.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    proc.communicate()


def run_lean(text: str, workdir: Path, name: str = "Check", timeout: int | None = 1200, keep: bool = False,
             lean_path: Path | None = None, olean: bool = False, memory_mb: int | None = None,
             one_thread: bool = False, on_start=None, json_msgs: bool = False) -> LeanResult:
    """`memory_mb`: Lean's memory limit (`-M`). `on_start`: called with the started process, e.g. to
    stop it; that can only make the run fail. `json_msgs`: run `lean --json`, which keeps info
    messages (`#check`, `#reduce`) apart from errors; `output` is then Lean's JSON lines."""
    ensure_library(["TamarinLib"])
    workdir.mkdir(parents=True, exist_ok=True)
    h = hashlib.sha256(text.encode()).hexdigest()[:12]
    path = (workdir / f"{name}_{h}.lean") if not keep else (workdir / f"{name}.lean")
    path.write_text(text)
    # `lake env lean` starts `lean` as a child: run it in its own process group and kill the
    # whole group on timeout, otherwise the child survives and keeps the pipes open.
    opts = ["-R", str(workdir.resolve()), "-o", str(path.with_suffix(".olean").resolve())] if olean else []
    env = None
    if lean_path:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(filter(None, [str(lean_path.resolve()),
                                                                       os.environ.get("LEAN_PATH")])))
    opts += ["-M", str(memory_mb)] if memory_mb else []
    opts += ["-j", "1"] if one_thread else []
    opts += ["--json"] if json_msgs else []
    proc = subprocess.Popen(["lake", "env", "lean", *opts, str(path.resolve())], cwd=LEAN_DIR, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                            start_new_session=True)
    if on_start:
        on_start(proc)
    try:
        stdout, stderr = proc.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        proc.communicate()
        if not keep:
            try:
                path.unlink()
            except OSError:
                pass
        return LeanResult(False, [LeanMsg(0, 0, "error", f"Lean timed out after {timeout}s")], "", True)
    p = subprocess.CompletedProcess(proc.args, proc.returncode, stdout, stderr)
    if not keep:
        try:
            path.unlink()
        except OSError:
            pass
    out = (p.stdout or "") + (p.stderr or "")
    msgs = parse_json_messages(out) if json_msgs else parse_messages(out)
    ok = p.returncode == 0 and not any(m.severity == "error" for m in msgs)
    return LeanResult(ok, msgs, out)


def axioms_report(out: str) -> dict:
    """Parse `#print axioms` outputs: name -> set of axioms (all reported for that name)."""
    res = {}
    for m in re.finditer(r"'([\w.']+)' depends on axioms: \[([^\]]*)\]", out):
        res.setdefault(m.group(1), set()).update(a.strip() for a in m.group(2).split(",") if a.strip())
    for m in re.finditer(r"'([\w.']+)' does not depend on any axioms", out):
        res.setdefault(m.group(1), set())
    return res
