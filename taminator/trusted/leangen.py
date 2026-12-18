# TRUSTED: part of Taminator's trusted code base.
"""Deterministic translation of a parsed theory into Lean proof obligations.

For a theory `T` the generated prelude defines (in `namespace LM_T`)
  * `thy : Theory` (all function symbols and all equations, with the builtins expanded by
    `builtins.py`; protocol rules; restrictions; lemmas),
  * one `Rule` definition per protocol rule (`rule_<name>`) and one `Formula` per
    restriction (`restriction_<name>`) and lemma (`lemma_<name>`).
For every lemma `L` there are two candidate theorems (exactly one is true):
  * all-traces:   `L_verified : thy.AllTraces lemma_L`   / `L_falsified : ¬ thy.AllTraces lemma_L`
  * exists-trace: `L_verified : thy.ExistsTrace lemma_L` / `L_falsified : ¬ thy.ExistsTrace lemma_L`
With `--msr`, the pseudo-lemma `MSR` (quant "msr", proved first) has the candidates
  `MSR_verified : thy.MSR` / `MSR_falsified : ¬ thy.MSR` (all rules, protocol and adversary).
"""
from __future__ import annotations

import re
from dataclasses import replace

from . import builtins
from .spthy import App, F, Fact, Lemma, Pub, TheoryAST, Var


MSR = "MSR"


def msr_lemma() -> Lemma:
    """The pseudo-lemma stating that the rules satisfy MSR1-MSR3 (Meier 2013)."""
    return Lemma(MSR, "msr", None, "the rules of the theory (protocol and adversary rules) satisfy "
                 "the MSR conditions MSR1-MSR3 (Meier 2013, pp. 12, 77; `Theory.MSR`)")


def with_msr(thy: TheoryAST) -> TheoryAST:
    """The theory with the pseudo-lemma `MSR` before its lemmas."""
    if any(l.name == MSR for l in thy.lemmas):
        if all(l.quant == "msr" for l in thy.lemmas if l.name == MSR):
            return thy
        raise ValueError(f"the theory has a lemma named `{MSR}`, which clashes with the MSR check")
    return replace(thy, lemmas=[msr_lemma()] + thy.lemmas)


def lean_str(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def lean_comment(s: str) -> str:
    """Text inside a Lean comment: comments nest, so `/-` and `-/` are broken up."""
    return s.replace("/-", "/ -").replace("-/", "- /")


def lean_ident(s: str) -> str:
    return re.sub(r"[^A-Za-z0-9_]", "_", s)


def var(v: Var) -> str:
    """`x.i` is the variable named `x.i` (`x` if i = 0)."""
    name = v.name if not v.idx else f"{v.name}.{v.idx}"
    return f"⟨{lean_str(name)}, .{v.sort}⟩"


def tvar(i: str) -> str:
    return f"⟨{lean_str(i)}, .temp⟩"


def term(t) -> str:
    if isinstance(t, Var):
        return f".var {var(t)}"
    if isinstance(t, Pub):
        return f".const (.pub {lean_str(t.name)})"
    if isinstance(t, App):
        return f".app ⟨{lean_str(t.fun)}, {len(t.args)}⟩ [" + ", ".join(term(a) for a in t.args) + "]"
    raise TypeError(t)


def fact(f: Fact) -> str:
    return f"⟨⟨{lean_str(f.name)}, {'true' if f.persistent else 'false'}, {len(f.args)}⟩, [" + \
        ", ".join(term(a) for a in f.args) + "]⟩"


def facts(fs) -> str:
    """A multiset of facts, written as a list."""
    if not fs:
        return "([] : List Fact)"
    return "([" + ",\n     ".join(fact(f) for f in fs) + "] : List Fact)"


def formula(f: F, ind: int = 2) -> str:
    k, a = f.kind, f.args
    pad = " " * ind
    if k == "act":
        if a[0].name in ("KU", "KD"):
            raise ValueError(f"{a[0].name} atoms are not supported")
        return f".act {fact(a[0])} {lean_str(a[1])}"
    if k in ("tplt", "tpeq"):
        return f".{k} {lean_str(a[0])} {lean_str(a[1])}"
    if k in ("true", "false"):
        return ".top" if k == "true" else ".bot"
    if k == "eq":
        return f".eq ({term(a[0])}) ({term(a[1])})"
    if k == "not":
        return f".not ({formula(a[0], ind + 2)})"
    if k in ("and", "or", "imp"):
        return (f".{k}\n{pad}({formula(a[0], ind + 2)})\n{pad}({formula(a[1], ind + 2)})")
    if k in ("all", "ex"):
        v = tvar(a[0]) if isinstance(a[0], str) else var(a[0])
        return f".{k} {v} (\n{pad}{formula(a[1], ind + 2)})"
    raise ValueError(k)


def lean_set(items, sep=", ") -> str:
    """A Lean set literal."""
    return "{" + sep.join(items) + "}" if items else "∅"


def equations(eqs) -> str:
    """Equations `(lhs, rhs)`, as a Lean set."""
    return lean_set([f"⟨{term(l)}, {term(r)}⟩" for l, r in eqs], ",\n    ")


def imports(thy: TheoryAST) -> str:
    return "import TamarinLib\n"


def namespace(thy: TheoryAST) -> str:
    return "LM_" + lean_ident(thy.name)


LEMMA_KIND = {"all-traces": ".forallTrace", "exists-trace": ".existsTrace"}


def prelude(thy: TheoryAST) -> str:
    """The theory definitions (without imports / namespace)."""
    out = []
    for r in thy.rules:
        src = "\n".join("  " + l.rstrip() for l in lean_comment(r.src).strip().splitlines() if l.strip())
        out.append(f"/-- Tamarin rule:\n{src}\n-/\n" if src else "")
        out.append(f"def rule_{lean_ident(r.name)} : Rule where\n"
                   f"  name := {lean_str(r.name)}\n"
                   f"  prems := {facts(r.prems)}\n"
                   f"  acts := {facts(r.acts)}\n"
                   f"  concs := {facts(r.concs)}\n")
    for rs in thy.restrictions:
        out.append(f"/-- restriction {rs.name}: \"{lean_comment(rs.src)}\" -/\n"
                   f"def restriction_{lean_ident(rs.name)} : Formula :=\n  {formula(rs.formula, 4)}\n")
    # builtins are expanded here: Lean sees all function symbols and all equations
    funs = lean_set([f"⟨{lean_str(f.name)}, {f.arity}⟩" for f in builtins.functions(thy)])
    eqs = equations(builtins.equations(thy))
    rules = lean_set([f"rule_{lean_ident(r.name)}" for r in thy.rules])
    lemmas = [l for l in thy.lemmas if l.quant != "msr"]
    for l in lemmas:
        src = "\n  ".join(x.rstrip() for x in lean_comment(l.src).splitlines() if x.strip())
        out.append(f"/-- lemma {l.name}: {l.quant}\n  \"{src}\" -/\n"
                   f"def lemma_{lean_ident(l.name)} : Formula :=\n  {formula(l.formula, 4)}\n")
    restr = lean_set([f"restriction_{lean_ident(r.name)}" for r in thy.restrictions])
    lems = lean_set([f"{LEMMA_KIND[l.quant]} {lean_str(l.name)} lemma_{lean_ident(l.name)}" for l in lemmas])
    out.append(f"/-- theory {thy.name} -/\n"
               f"def thy : Theory where\n"
               f"  name := {lean_str(thy.name)}\n"
               f"  sig := ⟨{funs}⟩\n"
               f"  equations := {eqs}\n"
               f"  rules := {rules}\n"
               f"  restrictions := {restr}\n"
               f"  lemmata := {lems}\n")
    return "\n".join(o for o in out if o)


def statement(thy: TheoryAST, lemma: Lemma, verdict: str) -> str:
    """Lean proposition for `verdict` ∈ {verified, falsified}."""
    if lemma.quant == "msr":
        p = "thy.MSR"
        return p if verdict == "verified" else f"¬ {p}"
    q = "AllTraces" if lemma.quant == "all-traces" else "ExistsTrace"
    p = f"thy.{q} lemma_{lean_ident(lemma.name)}"
    return p if verdict == "verified" else f"¬ {p}"


def theorem_name(lemma: Lemma, verdict: str) -> str:
    return f"{lean_ident(lemma.name)}_{verdict}"


def file_text(thy: TheoryAST, body: str, library: str = "") -> str:
    ns = namespace(thy)
    return (imports(thy) + f"open TamarinLib\n\nnamespace {ns}\n\n" + prelude(thy) + "\n" + library + body + f"\nend {ns}\n")
