"""Tamarin syntax for terms, facts and rules, for messages and the command line."""
from __future__ import annotations

from ..trusted.spthy import Fact, Pub, Rule, Term, Var


def show_term(t: Term) -> str:
    if isinstance(t, Var):
        p = {"fresh": "~", "pub": "$", "msg": ""}[t.sort]
        return f"{p}{t.name}" + (f".{t.idx}" if t.idx else "")
    if isinstance(t, Pub):
        return f"'{t.name}'"
    if t.fun == "pair":
        return f"<{show_term(t.args[0])}, {show_term(t.args[1])}>"
    return f"{t.fun}(" + ", ".join(show_term(a) for a in t.args) + ")"


def show_fact(f: Fact) -> str:
    return ("!" if f.persistent else "") + f.name + "(" + ", ".join(show_term(a) for a in f.args) + ")"


def describe_rule(r: Rule) -> str:
    acts = ", ".join(show_fact(f) for f in r.acts)
    return (f"rule {r.name}: [{', '.join(show_fact(f) for f in r.prems)}] "
            f"--[{acts}]-> [{', '.join(show_fact(f) for f in r.concs)}]")
