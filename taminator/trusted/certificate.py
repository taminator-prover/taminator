# TRUSTED: part of Taminator's trusted code base.
"""The certificate of a theory: the generated theory, the lemma library and every accepted
proof in one Lean file. A lemma counts as decided only if the certificate passes the check:

* by default, `lake comparator --paranoid`: in a sandbox, the certificate (the solution) must
  prove exactly the statements of a challenge that we generate from the theory alone (the
  theory and the main theorems, with `sorry`), including every definition they use, with only
  Lean's standard axioms, accepted by Lean's kernel and the independent checkers bundled with
  Lean;
* with the simple checker (`simple=True`), compiling the certificate with `#print axioms` for
  each main theorem.

The text the agent wrote is filtered (`leanrun.forbidden`) in both cases."""
from __future__ import annotations

import json
import shutil
import subprocess
import uuid
from pathlib import Path

from . import leangen, leanrun

# The challenge/solution modules of a comparator check live in `lean/Checks/<id>/` (library
# `Checks` in lean/lakefile.toml): the sandbox sees only the Lean project.
CHECKS = "Checks"


def indent(s: str, n: int = 2) -> str:
    return "\n".join((" " * n + l) if l.strip() else l for l in s.strip("\n").splitlines())


def entry_text(e) -> str:
    """A library entry (`name`, `statement`, `proof`, `kind`) as Lean source."""
    if e.kind == "def":
        return e.proof.strip() + "\n"
    return f"theorem {e.name} : {e.statement.strip()} := by\n{indent(e.proof)}\n"


def library_text(library) -> str:
    if not library:
        return ""
    return "/-! ## Lemma library -/\n\n" + "\n".join(entry_text(e) for e in library) + "\n"


def theorem_text(thy, lemma, verdict, proof, aux="") -> str:
    """The main theorem for `verdict` with its generated statement and the agent's proof."""
    name = leangen.theorem_name(lemma, verdict)
    stmt = leangen.statement(thy, lemma, verdict)
    if not aux.strip():
        return f"theorem {name} : {stmt} := by\n{indent(proof)}\n"
    # aux definitions live in their own namespace so that proofs of different lemmas
    # do not clash
    return (f"namespace {name}_aux\n{aux.strip()}\nend {name}_aux\n\n"
            f"open {name}_aux in\ntheorem {name} : {stmt} := by\n{indent(proof)}\n")


def challenge_text(thy, proofs) -> str:
    """The trusted challenge: the theory and the main theorems of `proofs`, unproved."""
    body = "\n".join(f"theorem {leangen.theorem_name(l, v)} : {leangen.statement(thy, l, v)} := by\n  sorry\n"
                     for l, v, _, _ in proofs)
    return leangen.file_text(thy, body, "")


def solution_text(thy, library, proofs) -> str:
    """The certificate without its `#print axioms` lines."""
    return "\n".join(x for x in certificate_text(thy, library, proofs).splitlines()
                     if not x.startswith("#print axioms")) + "\n"


def certificate_text(thy, library, proofs) -> str:
    """`proofs`: (lemma, verdict, proof, aux) of the decided lemmas, in theory order."""
    ns = leangen.namespace(thy)
    body = "\n".join(theorem_text(thy, l, v, p, a) for l, v, p, a in proofs)
    prints = "".join(f"#print axioms {ns}.{leangen.theorem_name(l, v)}\n" for l, v, _, _ in proofs)
    return leangen.file_text(thy, body, library_text(library)) + "\n" + prints


def check(thy, library, proofs, workdir: Path, memory_mb: int | None = None, on_start=None,
          simple: bool = False):
    """Filters the agent-written text and checks the certificate (see the module docstring).
    Returns (ok, message, Lean result or None); the result is only given by the simple checker."""
    for e in library:
        if bad := leanrun.forbidden(entry_text(e)):
            return False, f"forbidden construct in library entry `{e.name}`: {bad}", None
    for l, v, p, a in proofs:
        if bad := leanrun.forbidden(p) or leanrun.forbidden(a):
            return False, f"forbidden construct in {leangen.theorem_name(l, v)}: {bad}", None
    if simple:
        return check_simple(thy, library, proofs, workdir, memory_mb, on_start)
    return check_comparator(thy, library, proofs, workdir, on_start)


def check_comparator(thy, library, proofs, workdir: Path, on_start=None, timeout: int | None = 3600):
    """`lake comparator --paranoid` on the challenge and the certificate."""
    leanrun.ensure_library(["TamarinLib"])
    workdir.mkdir(parents=True, exist_ok=True)
    (workdir / "Certificate.lean").write_text(certificate_text(thy, library, proofs))
    if not proofs:
        return True, "ok", None
    tag = "C" + uuid.uuid4().hex[:12]
    mod = f"{CHECKS}.{tag}"
    d = leanrun.LEAN_DIR / CHECKS / tag
    d.mkdir(parents=True)
    ns = leangen.namespace(thy)
    try:
        (d / "Challenge.lean").write_text(challenge_text(thy, proofs))
        (d / "Solution.lean").write_text(solution_text(thy, library, proofs))
        cfg = workdir / "comparator.json"
        cfg.write_text(json.dumps({
            "challenge_module": f"{mod}.Challenge", "solution_module": f"{mod}.Solution",
            "theorem_names": [f"{ns}.{leangen.theorem_name(l, v)}" for l, v, _, _ in proofs],
            "permitted_axioms": sorted(leanrun.AXIOMS_OK)}, indent=2))
        proc = subprocess.Popen(["lake", "comparator", "--paranoid", "--config", str(cfg.resolve())],
                                cwd=leanrun.LEAN_DIR, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                text=True, start_new_session=True)
        if on_start:
            on_start(proc)
        try:
            out, _ = proc.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            leanrun.kill_group(proc)
            return False, f"comparator timed out after {timeout}s", None
        (workdir / "comparator.log").write_text(out)
        if proc.returncode == 0:
            return True, "ok", None
        if proc.returncode == 2:
            return False, ("comparator could not start (it needs `bwrap` with unprivileged user "
                           "namespaces; see README.md), or use the simple checker "
                           "(--simple-checker):\n" + out[-3000:]), None
        return False, "comparator rejected the certificate:\n" + out[-3000:], None
    finally:
        shutil.rmtree(d, ignore_errors=True)
        # the build outputs of the check (`lib/lean/Checks/<id>`, `ir/Checks/<id>`, ...)
        for b in (leanrun.LEAN_DIR / ".lake" / "build").glob(f"**/{CHECKS}/{tag}"):
            shutil.rmtree(b, ignore_errors=True)


def check_simple(thy, library, proofs, workdir: Path, memory_mb: int | None = None, on_start=None):
    """Compiles the certificate and checks the axioms of its main theorems (`#print axioms`)."""
    res = leanrun.run_lean(certificate_text(thy, library, proofs), workdir, "Certificate", keep=True,
                           timeout=None, memory_mb=memory_mb, one_thread=True, on_start=on_start)
    if not res.ok:
        return False, "Lean errors", res
    ax = leanrun.axioms_report(res.output)
    for l, v, _, _ in proofs:
        full = f"{leangen.namespace(thy)}.{leangen.theorem_name(l, v)}"
        if full not in ax or not ax[full] <= leanrun.AXIOMS_OK:
            return False, f"axiom check failed for {full}: {ax.get(full)}", res
    return True, "ok", res
