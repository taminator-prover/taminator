# TRUSTED: part of Taminator's trusted code base.
"""Parser for Tamarin security protocol theories (`.spthy`).

The syntax is the lark grammar `spthy.lark`, which follows tamarin-prover
(`lib/theory/src/Theory/Text/Parser/*.hs`) and is parsed with LALR(1) in strict mode, so it
is unambiguous. `Checker` then builds the AST and checks what the grammar cannot: the
signature, the builtins that operators need, sorts, and the variables in scope.

Supported top-level items: `builtins`, `functions`, `equations`, `rule` (with `let ... in`),
`restriction` (and the legacy `axiom`), `lemma`; formal comments (`section{* *}`,
`text{* *}`, ...), `heuristic:` and `options:` are skipped.

Unsupported (rejected with an error): SAPIC processes, macros, predicates, `diff`,
bilinear pairing, natural numbers (`builtins: natural-numbers`, `%1`, `%x`, `%+`), the subterm
predicate `<<`, embedded restrictions `_restrict`, explicit variants, `[destructor]`
and `[private]` symbols, proof scripts after lemmas, `KU` and `KD` atoms (use `K`), fresh name constants
`~'n'`, and preprocessor directives. Each fact
symbol has one arity; the reserved facts `Fr`, `In`, `Out` and `K` have arity 1.
"""
from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Union

from lark import Lark, Token, Tree
from lark.exceptions import UnexpectedCharacters, UnexpectedInput, UnexpectedToken


class SpthyError(Exception):
    def __init__(self, msg: str, line: int = 0):
        super().__init__(f"line {line}: {msg}" if line else msg)
        self.msg, self.line = msg, line


# ====================================================================== AST

@dataclass(frozen=True)
class Var:
    name: str
    idx: int
    sort: str            # "fresh" | "pub" | "msg"


@dataclass(frozen=True)
class Pub:              # public name constant 'c'
    name: str


@dataclass(frozen=True)
class App:
    fun: str
    args: tuple


Term = Union[Var, Pub, App]


@dataclass(frozen=True)
class Fact:
    name: str
    persistent: bool
    args: tuple


@dataclass
class Rule:
    name: str
    prems: list
    acts: list
    concs: list
    line: int = 0
    src: str = ""


@dataclass
class FunSym:
    name: str
    arity: int


@dataclass
class Equation:
    lhs: Term
    rhs: Term


@dataclass
class F:
    """Formula node: kind in act, tplt, tpeq, eq, not, and, or, imp, all, ex.
    `all`/`ex` bind a `Var` (message sorts) or a `str` (a timepoint)."""
    kind: str
    args: tuple = ()


@dataclass
class Lemma:
    name: str
    quant: str          # "all-traces" | "exists-trace"
    formula: F
    src: str = ""
    line: int = 0


@dataclass
class Restriction:
    name: str
    formula: F
    src: str = ""


@dataclass
class TheoryAST:
    name: str
    builtins: list = field(default_factory=list)
    functions: list = field(default_factory=list)
    equations: list = field(default_factory=list)
    rules: list = field(default_factory=list)
    restrictions: list = field(default_factory=list)
    lemmas: list = field(default_factory=list)

    def all_funs(self) -> dict:
        funs = {f.name: f for f in BUILTIN_FUNS["pairing"]}
        for b in self.builtins:
            for f in BUILTIN_FUNS[b]:
                funs[f.name] = f
        for f in self.functions:
            funs[f.name] = f
        return funs


# Function symbols of the builtins (their equations are in builtins.py)
BUILTIN_FUNS = {
    "pairing": [FunSym("pair", 2), FunSym("fst", 1), FunSym("snd", 1)],
    "hashing": [FunSym("h", 1)],
    "symmetric-encryption": [FunSym("senc", 2), FunSym("sdec", 2)],
    "asymmetric-encryption": [FunSym("aenc", 2), FunSym("adec", 2), FunSym("pk", 1)],
    "signing": [FunSym("sign", 2), FunSym("verify", 3), FunSym("pk", 1), FunSym("true", 0)],
    "revealing-signing": [FunSym("revealSign", 2), FunSym("revealVerify", 3), FunSym("getMessage", 1),
                          FunSym("pk", 1), FunSym("true", 0)],
    "diffie-hellman": [FunSym("exp", 2), FunSym("mult", 2), FunSym("inv", 1), FunSym("one", 0),
                       FunSym("DH_neutral", 0)],
    "xor": [FunSym("xor", 2), FunSym("zero", 0)],
    "multiset": [FunSym("union", 2)],
}
# operator -> (function symbol, builtin that declares it)
OPERATORS = {"union": ("union", "multiset"), "xor": ("xor", "xor"), "mult": ("mult", "diffie-hellman"),
             "exp": ("exp", "diffie-hellman")}
SORTS = ("msg", "fresh", "pub")
UNSUPPORTED_ITEMS = {"predicates", "predicate", "macros", "process", "let", "export", "tactic", "diffLemma",
                     "test", "equivLemma", "diffEquivLemma", "accountability"}

PARSER = Lark(Path(__file__).with_name("spthy.lark").read_text(), parser="lalr", strict=True,
              propagate_positions=True)
COMMENT = re.compile(r"/\*.*?(?:\*/|\Z)|//[^\n]*|'[^']*(?:'|\Z)", re.DOTALL)


def strip_comments(text: str) -> str:
    """Blank out `/* */` and `//` comments, keeping newlines (for line numbers) and quoted names."""
    return COMMENT.sub(lambda m: m[0] if m[0][0] == "'" else re.sub(r"[^\n]", " ", m[0]), text)


def parse_theory(text: str) -> TheoryAST:
    clean = strip_comments(text)
    try:
        tree = PARSER.parse(clean)
    except UnexpectedInput as e:
        raise syntax_error(e, clean) from None
    return Checker(clean).theory(tree)


def parse_file(path) -> TheoryAST:
    return parse_theory(Path(path).read_text())


def syntax_error(e: UnexpectedInput, text: str) -> SpthyError:
    """lark's error as a SpthyError, naming the unsupported feature where there is one."""
    if isinstance(e, UnexpectedToken):
        tok, item = e.token, {"RULE", "LEMMA"} <= set(e.expected)
        if item and tok in UNSUPPORTED_ITEMS:
            return SpthyError(f"`{tok}` is not supported", e.line)
        if item and tok == "variants":
            return SpthyError("explicit rule variants are not supported", e.line)
        if item and tok == "#":
            return SpthyError("preprocessor directives (#ifdef, #include) are not supported", e.line)
        if item and text[:tok.start_pos].rstrip().endswith('"'):
            return SpthyError("proof scripts after lemmas are not supported (remove them)", e.line)
        if "AT" in e.expected:
            return SpthyError("predicates are not supported (expected `@` after the fact)", e.line)
        if tok == "#" and re.search(r"\blast\s*\($", text[:tok.start_pos].rstrip()):
            return SpthyError("`last(#i)` is not supported", e.line)
        if tok == "#":
            return SpthyError("temporal variables cannot occur in messages", e.line)
        if tok.type == "$END":
            return SpthyError("unexpected end of input (missing `end`?)", e.line)
        return SpthyError(f"unexpected {str(tok)!r}", e.line)
    if isinstance(e, UnexpectedCharacters):
        return SpthyError(f"unexpected character {e.char!r}", e.line)
    return SpthyError("unexpected end of input")


def name_idx(s: str) -> tuple[str, int]:
    """`x.1` -> ("x", 1)."""
    name, _, idx = str(s).partition(".")
    return name, int(idx or 0)


def pairs(ts: list) -> Term:
    return ts[0] if len(ts) == 1 else App("pair", (ts[0], pairs(ts[1:])))


class Checker:
    """Builds the AST from lark's tree, item by item in source order, and checks what the
    grammar cannot."""

    def __init__(self, text: str):
        self.text = text
        self.thy = TheoryAST("")

    def error(self, msg: str, node=None):
        line = node.line if isinstance(node, Token) else getattr(getattr(node, "meta", None), "line", 0)
        raise SpthyError(msg, line)

    def src(self, node) -> str:
        if isinstance(node, Token):
            return str(node)
        return self.text[node.meta.start_pos:node.meta.end_pos]

    def require(self, builtin: str, what: str, node):
        if builtin not in self.thy.builtins:
            self.error(f"{what} requires `builtins: {builtin}`", node)

    # ================================================================ theory

    def theory(self, tree: Tree) -> TheoryAST:
        name, *items = [c for c in tree.children if not (isinstance(c, Token) and c.type == "STRING")]
        self.thy = TheoryAST(str(name))
        handlers = {"builtins": self.builtins, "functions": self.functions, "equations": self.equations,
                    "rule": self.rule, "restriction": self.restriction, "lemma": self.lemma,
                    "ignored": lambda node: None}
        for item in items:
            handlers[item.data](item)
        self.check_wellformed()
        return self.thy

    def builtins(self, node: Tree):
        for b in node.children:
            name = "-".join(b.children)
            if name not in BUILTIN_FUNS or name == "pairing":
                self.error(f"builtin `{name}` is not supported", b)
            if name not in self.thy.builtins:
                self.thy.builtins.append(name)

    def functions(self, node: Tree):
        for d in node.children:
            name, arity, *attrs = d.children
            attrs = [a.strip() for t in attrs for a in t[1:-1].split(",")]
            for a in ("destructor", "private"):
                if a in attrs:
                    self.error(f"`[{a}]` function symbols are not supported", d)
            if name in self.thy.all_funs():
                self.error(f"function symbol `{name}` is already declared", d)
            self.thy.functions.append(FunSym(str(name), int(arity)))

    def equations(self, node: Tree):
        for e in node.children:
            if isinstance(e, Tree):          # not the `[...]` options
                self.thy.equations.append(Equation(self.term(e.children[0]), self.term(e.children[1])))

    def rule(self, node: Tree):
        parts = [c for c in node.children if isinstance(c, Tree) and c.data != "modulo"
                 or isinstance(c, Token) and c.type == "NAME"]
        name, *parts = parts
        lets = []
        if parts[0].data == "letblock":
            b = parts.pop(0).children
            for lhs, rhs in zip(b[::2], b[1::2]):
                v = self.term(lhs)
                if not isinstance(v, Var):
                    self.error("let-bindings must bind variables", lhs)
                lets.append((v, self.term(rhs)))
        prems, acts, concs = ([self.fact(f) for f in p.children] for p in parts)
        for f in prems + acts + concs:
            if f.name.startswith("_restrict"):
                self.error("embedded restrictions are not supported", node)
        # let-blocks: the substitution of the last binding is applied first
        for v, t in reversed(lets):
            prems, acts, concs = ([subst_fact(f, {v: t}) for f in fs] for fs in (prems, acts, concs))
        self.thy.rules.append(Rule(str(name), prems, acts, concs, node.meta.line, self.src(node)))

    def restriction(self, node: Tree):
        name, q1, f, q2 = node.children
        formula = self.formula(f, ())
        self.thy.restrictions.append(Restriction(str(name), formula, self.text[q1.end_pos:q2.start_pos].strip()))

    def lemma(self, node: Tree):
        name, *rest = [c for c in node.children if not (isinstance(c, Token) and c.type == "ATTRS")]
        quant = "all-traces"
        if rest[0].type in ("ALL_TRACES", "EXISTS_TRACE"):
            quant = "exists-trace" if rest.pop(0).type == "EXISTS_TRACE" else "all-traces"
        q1, f, q2 = rest
        self.thy.lemmas.append(Lemma(str(name), quant, self.formula(f, ()),
                                     self.text[q1.end_pos:q2.start_pos].strip(), node.meta.line))

    def check_wellformed(self):
        """A few of Tamarin's well-formedness checks."""
        for r in self.thy.rules:
            for f in r.concs:
                if f.name in ("Fr", "In"):
                    raise SpthyError(f"rule {r.name}: `{f.name}` facts cannot occur in conclusions", r.line)
            for f in r.prems:
                if f.name == "Out":
                    raise SpthyError(f"rule {r.name}: `Out` facts cannot occur in premises", r.line)
            for f in r.prems + r.concs + r.acts:
                if f.name in ("K", "KU", "KD"):
                    raise SpthyError(f"rule {r.name}: `{f.name}` is reserved", r.line)
        arity = {"Fr": 1, "In": 1, "Out": 1, "K": 1}
        for r in self.thy.rules:
            for f in r.prems + r.concs + r.acts:
                k = arity.setdefault(f.name, len(f.args))
                if k != len(f.args):
                    raise SpthyError(f"rule {r.name}: fact `{f.name}` is used with arity {len(f.args)}, "
                                     f"but elsewhere with arity {k}", r.line)
        names = [r.name for r in self.thy.rules]
        for n in names:
            if names.count(n) > 1:
                raise SpthyError(f"duplicate rule name `{n}`")
        lnames = [l.name for l in self.thy.lemmas] + [r.name for r in self.thy.restrictions]
        for n in lnames:
            if lnames.count(n) > 1:
                raise SpthyError(f"duplicate lemma/restriction name `{n}`")

    # ================================================================ terms and facts

    def fun(self, tok: Token) -> FunSym:
        if tok == "diff":
            self.error("`diff` (observational equivalence) is not supported", tok)
        f = self.thy.all_funs().get(str(tok))
        if f is None:
            self.error(f"unknown operator `{tok}'", tok)
        return f

    def term(self, t: Tree) -> Term:
        k, c = t.data, t.children
        if k == "pair":
            return App("pair", (self.term(c[0]), self.term(c[1])))
        if k in OPERATORS:
            fun, builtin = OPERATORS[k]
            self.require(builtin, {"union": "`++`", "xor": "`⊕`", "mult": "`*`", "exp": "`^`"}[k], t)
            return App(fun, (self.term(c[0]), self.term(c[1])))
        if k == "app":
            f, args = self.fun(c[0]), [self.term(a) for a in c[1:]]
            if f.arity == 1 and len(args) > 1:          # `h(a, b)` is `h(<a, b>)`
                args = [pairs(args)]
            if len(args) != f.arity:
                self.error(f"operator `{f.name}` has arity {f.arity}, but here it is used with arity {len(args)}", t)
            return App(f.name, tuple(args))
        if k == "curly":                                # `f{a}b` is `f(a, b)`
            f = self.fun(c[0])
            if f.arity != 2:
                self.error("only operators of arity 2 can be written using the `op{t1}t2' notation", t)
            return App(f.name, (self.term(c[1]), self.term(c[2])))
        if k == "number":
            if c[0] != "1" or len(c) == 2:
                self.error(f"expected a term, found {self.src(t)!r}", t)
            self.require("diffie-hellman", "`1`", t)
            return App("one", ())
        if k == "pub_const":
            return Pub(c[0][1:-1])
        if k in ("fresh_var", "pub_var"):
            return Var(*name_idx(c[0]), "fresh" if k == "fresh_var" else "pub")
        if k == "var":
            if c[0] == "diff":
                self.error("`diff` (observational equivalence) is not supported", t)
            name, idx = name_idx(c[0])
            if len(c) == 1:
                f = self.thy.all_funs().get(name)
                if f is not None and f.arity == 0 and not idx:
                    return App(name, ())
                return Var(name, idx, "msg")
            if c[1] not in SORTS:
                self.error(f"unknown sort `{c[1]}`", t)
            return Var(name, idx, str(c[1]))
        self.error(f"expected a term, found {self.src(t)!r}", t)

    def fact(self, node: Tree) -> Fact:
        c = [x for x in node.children if not (isinstance(x, Token) and x.type == "ATTRS")]
        persistent = c[0].type == "BANG"
        name, *args = c[1:] if persistent else c
        if not name[:1].isupper():
            self.error(f"facts must start with an upper-case letter: `{name}`", name)
        return Fact(str(name), persistent, tuple(self.term(a) for a in args))

    # ================================================================ formulas

    def formula(self, t: Tree, scope: tuple) -> F:
        """`scope` lists the bound variables, innermost last: ("time", name) or ("msg", Var)."""
        k, c = t.data, t.children
        if k == "iff":
            self.error("`<=>` is not supported; write both implications", t)
        if k == "imp" and c[1].data == "false":
            # `φ ==> F` is `not φ`; the book's formulas have no ⊥ (Tamarin book, p. 55)
            return F("not", (self.formula(c[0], scope),))
        if k in ("imp", "or", "and"):
            return F(k, (self.formula(c[0], scope), self.formula(c[1], scope)))
        if k == "not":
            return F("not", (self.formula(c[0], scope),))
        if k in ("false", "true"):
            return F(k, ())
        if k in ("forall", "exists"):
            vs = [self.qvar(v) for v in c[:-1]]
            body = self.formula(c[-1], scope + tuple(vs))
            for _, v in reversed(vs):
                body = F("all" if k == "forall" else "ex", (v, body))
            return body
        if k == "action":
            fact = self.fact(c[0])
            # The adversary's action is the persistent `!K(t)` (rule `MD.inn`); Tamarin writes it
            # as `K(t) @ i` or `!K(t) @ i`. For other facts `!` is part of the fact, as in rule
            # actions (`--[ !F(x) ]->` is matched by `!F(x) @ i`, not by `F(x) @ i`).
            persistent = fact.persistent or fact.name == "K"
            if fact.name in ("KU", "KD"):
                self.error(f"`{fact.name}` atoms are not supported; use `K(t) @ i` (the adversary sends t at i)", c[0])
            if fact.name == "K" and len(fact.args) != 1:
                self.error("`K` takes one argument", c[0])
            args = tuple(self.resolve(a, scope, c[0]) for a in fact.args)
            return F("act", (Fact(fact.name, persistent, args), self.tvar(c[1], scope)))
        if k in ("less", "equal"):
            i = self.timepoint(c[0], scope)
            if i is not None:
                j = self.timepoint(c[1], scope)
                if j is None:
                    self.error(f"unbound temporal variable `{self.src(c[1])}`", c[1])
                return F("tplt" if k == "less" else "tpeq", (i, j))
            if k == "less":
                self.error("`<` compares temporal variables", t)
            if c[1].data == "timepoint":
                self.error("temporal variables cannot occur in messages", c[1])
            return F("eq", (self.resolve(self.term(c[0]), scope, c[0]), self.resolve(self.term(c[1]), scope, c[1])))
        self.error(f"unexpected {self.src(t)!r} in formula", t)

    def qvar(self, v: Tree):
        """A quantified variable: `#i`, `~x`, `$x`, `x`, `x:sort`, `i:node`."""
        k, c = v.data, v.children
        if k in ("fresh_var", "pub_var"):
            t = self.term(v)
            if not isinstance(t, Var):
                self.error(f"expected a variable, found {self.src(v)!r}", v)
            return ("msg", t)
        if c[0].type == "HASH":
            return ("time", str(c[1]))
        if len(c) == 2 and c[1] in ("node", "temporal"):
            return ("time", str(c[0]))
        if len(c) == 2 and c[1] not in SORTS:
            self.error(f"unknown sort `{c[1]}`", v)
        return ("msg", Var(*name_idx(c[0]), str(c[1]) if len(c) == 2 else "msg"))

    def bound_time(self, n: str, hashed: bool, scope: tuple, node) -> str:
        for kind, v in reversed(scope):
            if kind == "time" and v == n:
                return n
            if kind == "msg" and v.name == n and not hashed:
                break
        self.error(f"unbound temporal variable `{n}`", node)

    def tvar(self, t: Tree, scope: tuple) -> str:
        """A timepoint reference: `#i` or `i` (must be bound as temporal)."""
        return self.bound_time(str(t.children[-1]), len(t.children) == 2, scope, t)

    def timepoint(self, op: Tree, scope: tuple):
        """The temporal variable an operand of `<` or `=` refers to, or None for a message term."""
        if op.data == "timepoint":
            return self.bound_time(str(op.children[1]), True, scope, op)
        if op.data == "var" and len(op.children) == 1:
            for kind, v in reversed(scope):
                if kind == "time" and v == op.children[0]:
                    return str(op.children[0])
                if kind == "msg" and v.name == op.children[0]:
                    return None
        return None

    def resolve(self, t: Term, scope: tuple, node) -> Term:
        """Bind the variables of a formula term to their quantifiers (sorts come from
        the binder; prefixed variables must agree with it)."""
        if isinstance(t, Var):
            for kind, v in reversed(scope):
                if kind == "msg" and v.name == t.name and v.idx == t.idx:
                    if t.sort != "msg" and t.sort != v.sort:
                        continue
                    return v
            self.error(f"unbound variable `{t.name}` in formula", node)
        if isinstance(t, App):
            return App(t.fun, tuple(self.resolve(a, scope, node) for a in t.args))
        return t


def subst_term(t: Term, s: dict) -> Term:
    if isinstance(t, Var):
        return s.get(t, t)
    if isinstance(t, App):
        return App(t.fun, tuple(subst_term(a, s) for a in t.args))
    return t


def subst_fact(f: Fact, s: dict) -> Fact:
    return Fact(f.name, f.persistent, tuple(subst_term(a, s) for a in f.args))
