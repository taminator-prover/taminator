# TRUSTED: part of Taminator's trusted code base.
"""Tamarin's builtin theories, expanded before the translation to Lean.

Mirrors tamarin-prover's `lib/term/src/Term/Builtin/{Signature,Rules}.hs`. The Lean theory
only sees the resulting function symbols and equations (`functions`, `equations`).

`EQUATIONS[b]` are the equations of builtin `b` (AC operators by their associativity and
commutativity axioms); pairing is always present.
"""
from __future__ import annotations

from .spthy import BUILTIN_FUNS, App, TheoryAST, Var


def x(i: int) -> Var:
    return Var("x", i, "msg")


def f(name: str, *args) -> App:
    return App(name, tuple(args))


def ac(s: str) -> list:
    """Associativity and commutativity of the binary symbol `s`."""
    return [(f(s, x(1), x(2)), f(s, x(2), x(1))),
            (f(s, f(s, x(1), x(2)), x(3)), f(s, x(1), f(s, x(2), x(3))))]


def _dh() -> list:
    m = lambda a, b: f("mult", a, b)
    e = lambda a, b: f("exp", a, b)
    one = f("one")
    return ac("mult") + [
        (m(x(1), one), x(1)),
        (m(x(1), f("inv", x(1))), one),
        (e(e(x(1), x(2)), x(3)), e(x(1), m(x(2), x(3)))),
        (e(x(1), one), x(1)),
        (e(f("DH_neutral"), x(1)), f("DH_neutral")),
    ]


EQUATIONS = {
    "pairing": [(f("fst", f("pair", x(1), x(2))), x(1)),
                (f("snd", f("pair", x(1), x(2))), x(2))],
    "hashing": [],
    "symmetric-encryption": [(f("sdec", f("senc", x(1), x(2)), x(2)), x(1))],
    "asymmetric-encryption": [(f("adec", f("aenc", x(1), f("pk", x(2))), x(2)), x(1))],
    "signing": [(f("verify", f("sign", x(1), x(2)), x(1), f("pk", x(2))), f("true"))],
    "revealing-signing": [(f("revealVerify", f("revealSign", x(1), x(2)), x(1), f("pk", x(2))), f("true")),
                          (f("getMessage", f("revealSign", x(1), x(2))), x(1))],
    "diffie-hellman": _dh(),
    "xor": ac("xor") + [(f("xor", x(1), f("zero")), x(1)), (f("xor", x(1), x(1)), f("zero"))],
    "multiset": ac("union"),
}


def functions(thy: TheoryAST) -> list:
    """All function symbols: pairing, the builtins' and the user's (each name once)."""
    out: dict = {}
    for b in ["pairing"] + list(thy.builtins):
        for s in BUILTIN_FUNS[b]:
            out.setdefault(s.name, s)
    for s in thy.functions:
        out.setdefault(s.name, s)
    return list(out.values())


def equations(thy: TheoryAST) -> list:
    """All equations: pairing's, the builtins' and the user's, as (lhs, rhs) pairs."""
    eqs = []
    for b in ["pairing"] + list(thy.builtins):
        eqs += EQUATIONS[b]
    return eqs + [(e.lhs, e.rhs) for e in thy.equations]


assert set(EQUATIONS) == set(BUILTIN_FUNS), "every builtin needs its equations"
