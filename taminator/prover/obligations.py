"""Workspace of a theory: Lean check files, the lemma library, the proof cache and the
certificate.

Layout (next to the .spthy file): `.taminator/<stem>/`
  * `Obligations.lean`  all proof obligations with `sorry` (for inspection)
  * `library.json`      auxiliary lemmas proved by the agent (per theory)
  * `proofs.json`       accepted proofs, keyed by lemma name, with the statement hash
  * `Certificate.lean`  every proof, checked in one file, with `#print axioms`
  * `lib/`              the prelude and library compiled as Lean modules, imported by checks
"""
from __future__ import annotations

import hashlib
import json
import re
import threading
from collections import Counter
from dataclasses import asdict, dataclass, replace
from pathlib import Path

from ..trusted import certificate, leangen, leanrun
from ..trusted.spthy import Lemma, TheoryAST, parse_file
from . import leanjobs
from .journal import WORKSPACE

_NAME = re.compile(r"^[A-Za-z][A-Za-z0-9_']*$")

_TAMINATOR_SRC = Path(__file__).resolve().parents[2] / "lean" / "TamarinLib"
_DECL = re.compile(r"(?:/--(?P<doc>(?:(?!-/).)*?)-/\s*)?(?:@\[[^\]]*\]\s*)?(?:private\s+)?"
                   r"(?P<kind>theorem|lemma|def|abbrev|inductive|structure)\s+(?P<name>[^\s({\[:]+)"
                   r"(?P<sig>(?:(?!:=|\bwhere\b|\n\n).)*)", re.DOTALL)
_helper_decls: list[tuple[str, str, str]] = []


def helper_decls() -> list[tuple[str, str, str]]:
    """(name, declaration, docstring) of the declarations of the core and the helper library."""
    if not _helper_decls:
        for f in sorted((_TAMINATOR_SRC / "Core").glob("*.lean")) + sorted((_TAMINATOR_SRC / "Helpers").glob("*.lean")):
            for m in _DECL.finditer(f.read_text()):
                sig = " ".join(m.group("sig").split())
                decl = f"{m.group('kind')} {m.group('name')} {sig}".strip()
                _helper_decls.append((m.group("name"), decl, " ".join((m.group("doc") or "").split())))
    return _helper_decls


def search_helpers(query: str, limit: int = 25) -> str:
    """Declarations of the core and the helper library matching `query`: an exact (possibly
    unqualified) name, or keywords all occurring in the name, statement or docstring."""
    q = query.strip()
    words = q.lower().split()
    hits = [d for d in helper_decls() if d[0] == q or d[0].endswith("." + q)]
    hits += [d for d in helper_decls() if d not in hits
             and all(w in (d[0] + " " + d[1] + " " + d[2]).lower() for w in words)]
    out = [(f"/-- {doc} -/\n" if doc else "") + decl for _, decl, doc in hits[:limit]]
    if len(hits) > limit:
        out.append(f"... ({len(hits) - limit} more: use more specific keywords)")
    return "\n".join(out) or "no match"
_OPTION = re.compile(r"^\s*set_option\s+(maxHeartbeats|maxRecDepth)\s+(\d+)\s*$", re.MULTILINE)


def obligations_file(thy: TheoryAST) -> str:
    """All proof obligations with `sorry` (both verdicts), for inspection."""
    body = []
    for l in thy.lemmas:
        for v in ("verified", "falsified"):
            body.append(f"theorem {leangen.theorem_name(l, v)} : {leangen.statement(thy, l, v)} := by\n  sorry\n")
    return leangen.file_text(thy, "\n".join(body))


def proof_sources() -> list:
    """The Lean sources proofs depend on: everything but the tooling in `TamarinLib/Tools`."""
    root = leanrun.LEAN_DIR / "TamarinLib"
    return sorted(f for f in root.rglob("*.lean") if "Tools" not in f.relative_to(root).parts)


def lean_sources_hash() -> str:
    """Hash of the Lean model (trusted core and helper library): cached libraries and proofs
    are only valid for the Lean sources they were checked against."""
    h = hashlib.sha256()
    for f in proof_sources():
        h.update(str(f.relative_to(leanrun.LEAN_DIR)).encode())
        h.update(f.read_bytes())
    return h.hexdigest()[:16]


def theory_hash(thy: TheoryAST) -> str:
    """Hash of the theory without its lemmas, and of the Lean model: library lemmas stay valid
    when lemmas change, but not when the theory or the Lean model changes."""
    key = leangen.prelude(replace(thy, lemmas=[])) + lean_sources_hash()
    return hashlib.sha256(key.encode()).hexdigest()[:16]


def lemma_text(lemma: Lemma) -> str:
    """The Lean formula of a lemma (part of its proof-cache key)."""
    return leangen.formula(lemma.formula, 4) if lemma.formula is not None else lemma.quant


def format_errors(res: leanrun.LeanResult, text: str, first_line: int = 0, limit: int = 6000) -> str:
    """Errors with the offending source line, relative to `first_line` (the line where
    LLM-written text starts) when given."""
    lines = text.splitlines()
    out = []
    for m in res.messages:
        if m.severity == "warning":
            continue
        if not m.line:
            out.append(f"[{m.severity}] {m.text}")
            continue
        src = lines[m.line - 1].strip() if 0 < m.line <= len(lines) else ""
        loc = f"line {m.line - first_line}" if first_line and m.line > first_line else f"line {m.line}"
        out.append(f"[{m.severity}] {loc} (`{src[:120]}`):\n{m.text}")
    s = "\n\n".join(out) or res.output.strip() or "(no output)"
    return s if len(s) <= limit else s[:limit] + "\n... (truncated)"


def options_text(entries) -> str:
    """The top-level `set_option`s of library definitions still in effect after `entries`."""
    opts = {}
    for e in entries:
        if e.kind == "def":
            opts.update(_OPTION.findall(e.proof))
    return "".join(f"set_option {k} {v}\n" for k, v in opts.items())


def _rerun_note(res) -> str:
    """For an accepted run that was retried alone: why it took longer."""
    return " " + leanjobs.RERUN_NOTE.format(gb=leanjobs.MEMORY_MB / 1024) if res.exclusive else ""


def error_headline(msg: str) -> str:
    """The first error of a Lean answer in one line, e.g. "[error] line 3 (`simp`): unsolved goals"."""
    lines = [l.strip() for l in msg.strip().splitlines() if l.strip()]
    for i, l in enumerate(lines):
        if l.startswith("[error]"):
            return f"{l} {lines[i + 1] if i + 1 < len(lines) else ''}"[:200]
    return (lines[0] if lines else "")[:200]


_DOC = re.compile(r"/--.*?-/\n?|/-(?!-).*?-/\n?", re.DOTALL)
_LINE_COMMENT = re.compile(r"^\s*--.*\n?", re.MULTILINE)
_IDENT = re.compile(r"[A-Za-z_][\w'.]*")


def strip_comments(lean: str) -> str:
    """Lean source without doc comments, block comments and whole-line `--` comments."""
    return _LINE_COMMENT.sub("", _DOC.sub("", lean))


def identifiers(text: str) -> set:
    """The identifiers of a Lean text, dotted ones also by their components."""
    out = set()
    for w in _IDENT.findall(text):
        out.add(w)
        out.update(w.split("."))
    return out


class LibraryBuildError(Exception):
    pass


@dataclass
class LibLemma:
    """A library entry: a theorem (`statement`, `proof`) or, with kind == "def", raw Lean
    definitions (`proof` holds the source)."""
    name: str
    statement: str
    proof: str
    kind: str = "theorem"
    exclusive: bool = False         # its check needed more than a slot's memory
    lemma: str = ""                 # the lemma during whose run it was added ("" if unknown)

    def lean(self) -> str:
        return certificate.entry_text(self)

    @property
    def carries_defs(self) -> bool:
        """Definitions, or a theorem smuggling definitions in a `where` clause."""
        return self.kind == "def" or bool(re.search(r"^\s*where\b", self.proof, re.MULTILINE))

    def summary(self) -> str:
        """How the entry is shown to the agent: full source for definitions, the
        statement for theorems."""
        if self.carries_defs:
            return f"-- {self.name} (definitions, full source):\n{self.lean().rstrip()}"
        return f"theorem {self.name} : {' '.join(self.statement.split())}"


@dataclass
class Proof:
    verdict: str
    proof: str
    aux: str
    stmt_hash: str


class Workspace:
    def __init__(self, spthy: Path, workdir: Path | None = None, msr: bool = False):
        """With `msr`, or when a proof of `MSR` is cached, the pseudo-lemma `MSR` comes first."""
        self.spthy = Path(spthy)
        self.source = self.spthy.read_text()
        self.thy: TheoryAST = parse_file(self.spthy)
        self.dir = workdir or (self.spthy.parent / WORKSPACE / self.spthy.stem)
        self.dir.mkdir(parents=True, exist_ok=True)
        self.ns = leangen.namespace(self.thy)
        self.prelude = leangen.prelude(self.thy)
        self.thy_hash = theory_hash(self.thy)
        self.library: list[LibLemma] = self._load("library.json", LibLemma)
        self._backfill_lemmas()
        self.proofs: dict[str, Proof] = {k: Proof(**v) for k, v in self._load_json("proofs.json", {}).items()}
        if msr or leangen.MSR in self.proofs:
            self.thy = leangen.with_msr(self.thy)
        self.lib_dir = self.dir / "lib"
        self._lib_lock = threading.Lock()
        core = proof_sources() + [leanrun.LEAN_DIR / "lean-toolchain"]
        self._core_hash = hashlib.sha256("".join(p.read_text() for p in core).encode()).hexdigest()
        (self.dir / "Obligations.lean").write_text(obligations_file(self.thy))

    # ---------------------------------------------------------------- persistence
    def _load_json(self, name, default):
        p = self.dir / name
        if not p.exists():
            return default
        try:
            d = json.loads(p.read_text())
        except json.JSONDecodeError:
            return default
        if isinstance(d, dict) and d.get("theory_hash") not in (None, self.thy_hash):
            return default            # the theory changed: start over
        return d.get("data", default) if isinstance(d, dict) and "data" in d else default

    def _load(self, name, cls):
        return [cls(**x) for x in self._load_json(name, [])]

    def _save(self, name, data):
        (self.dir / name).write_text(json.dumps({"theory_hash": self.thy_hash, "data": data}, indent=1))

    def save(self):
        self._save("library.json", [asdict(l) for l in self.library])
        self._save("proofs.json", {k: asdict(v) for k, v in self.proofs.items()})

    def _backfill_lemmas(self):
        """For library entries saved without their lemma: the lemma from `prove.log`."""
        if all(e.lemma for e in self.library) or not (self.dir / "prove.log").exists():
            return
        owner = {}
        for m in re.finditer(r"\[([^\]\s]+)\] (?:library lemma (\S+) added|library definitions added: (\S+))",
                             (self.dir / "prove.log").read_text(errors="replace")):
            owner.setdefault(m.group(2) or m.group(3), m.group(1))
        for e in self.library:
            e.lemma = e.lemma or owner.get(e.name, "")

    # ---------------------------------------------------------------- Lean text
    def lemma(self, name: str):
        for l in self.thy.lemmas:
            if l.name == name:
                return l
        raise KeyError(name)

    def stmt_hash(self, lemma, verdict) -> str:
        key = self.thy_hash + lemma_text(lemma) + leangen.statement(self.thy, lemma, verdict)
        return hashlib.sha256(key.encode()).hexdigest()[:16]

    def earlier_theorems(self, lemma) -> str:
        """Accepted proofs of the lemmas stated before `lemma` (usable by name)."""
        out = []
        for l in self.thy.lemmas:
            if l.name == lemma.name:
                break
            p = self.proofs.get(l.name)
            if p and p.stmt_hash == self.stmt_hash(l, p.verdict):
                out.append(self.theorem_text(l, p.verdict, p.proof, p.aux))
        return "\n".join(out)

    def theorem_text(self, lemma, verdict, proof, aux="") -> str:
        return certificate.theorem_text(self.thy, lemma, verdict, proof, aux)

    def file(self, body: str) -> str:
        return self._module_header(self.library_module(), self.library) + body + f"\nend {self.ns}\n"

    # ---------------------------------------------------------------- compiled library
    def library_module(self) -> str:
        """The prelude and library compiled as a chain of Lean modules in `lib/`, so that checks
        import them instead of re-checking the library: `L_<h>` holds the prelude and the first
        k library entries (h hashes them) and imports a shorter one. A failed build raises
        `LibraryBuildError`. The certificate always has everything inline."""
        hs = [hashlib.sha256((self._core_hash + self.prelude).encode()).hexdigest()[:16]]
        for e in self.library:
            hs.append(hashlib.sha256((hs[-1] + e.lean()).encode()).hexdigest()[:16])
        mods = [f"L_{h}" for h in hs]
        with self._lib_lock:
            j = max((k for k, m in enumerate(mods) if (self.lib_dir / f"{m}.olean").exists()), default=None)
            if j is None:
                self._build_module(mods[0], leangen.file_text(self.thy, ""), False)
                j = 0
            if j < len(mods) - 1:
                text = (self._module_header(mods[j], self.library[:j])
                        + "\n".join(e.lean() for e in self.library[j:]) + f"\nend {self.ns}\n")
                self._build_module(mods[-1], text, any(e.exclusive for e in self.library[j:]))
            return mods[-1]

    def _module_header(self, module: str, entries) -> str:
        return (f"{leangen.imports(self.thy)}import {module}\nopen TamarinLib\n\nnamespace {self.ns}\n\n"
                + options_text(entries))

    def _build_module(self, module: str, text: str, exclusive: bool):
        """On one thread, so a build needs no more memory than its largest entry. No time limit:
        every entry has passed its check."""
        res = leanjobs.run(text, self.lib_dir, module, timeout=None, keep=True, lean_path=self.lib_dir,
                           olean=True, exclusive=exclusive, one_thread=True)
        if not res.ok:
            (self.lib_dir / f"{module}.olean").unlink(missing_ok=True)
            raise LibraryBuildError(f"compiling the lemma library failed:\n{format_errors(res, text)}")

    def run_lean(self, text: str, name: str, **kw) -> leanjobs.JobResult:
        return leanjobs.run(text, self.dir, name, lean_path=self.lib_dir, **kw)

    # ---------------------------------------------------------------- tools
    def log_attempt(self, kind: str, label: str, lean_text: str, response: str):
        """Save what the agent submitted and Lean's answer to `attempts/NNN_kind_label.lean`."""
        d = self.dir / "attempts"
        d.mkdir(exist_ok=True)
        n = self.attempt_count() + 1
        safe = re.sub(r"[^A-Za-z0-9_]", "_", label)[:60]
        resp = response.replace("-/", "- /")
        (d / f"{n:03d}_{kind}_{safe}.lean").write_text(f"{lean_text.rstrip()}\n\n/- RESPONSE:\n{resp}\n-/\n")

    def attempt_count(self) -> int:
        return len(list((self.dir / "attempts").glob("*.lean")))

    def _filter(self, *texts) -> str | None:
        for t in texts:
            bad = leanrun.forbidden(t)
            if bad:
                return f"REJECTED: forbidden construct in your Lean text: {bad}"
        return None

    def check(self, lemma, verdict, proof, aux="", record=True) -> tuple[bool, str]:
        bad = self._filter(proof, aux)
        if bad:
            if record:
                self.log_attempt("check", leangen.theorem_name(lemma, verdict),
                                 self.theorem_text(lemma, verdict, proof, aux), bad)
            return False, bad
        name = leangen.theorem_name(lemma, verdict)
        ok, msg = self._check(lemma, verdict, proof, aux, record, name)
        if record:
            self.log_attempt("check", name, self.theorem_text(lemma, verdict, proof, aux),
                             "ACCEPTED" if ok else msg)
        return ok, msg

    def _check(self, lemma, verdict, proof, aux, record, name) -> tuple[bool, str]:
        body = self.earlier_theorems(lemma) + "\n" + self.theorem_text(lemma, verdict, proof, aux) + \
            f"\n#print axioms {name}\n"
        text = self.file(body)
        first = text.count("\n", 0, text.index(f"theorem {name} :"))
        res = self.run_lean(text, "Check")
        if not res.ok:
            return False, "Lean errors:\n" + format_errors(res, text)
        ax = leanrun.axioms_report(res.output)
        used = next((v for k, v in ax.items() if k.endswith("." + name) or k == name), None)
        if used is None:
            return False, "internal error: no axiom report"
        if not used <= leanrun.AXIOMS_OK:
            return False, f"REJECTED: the proof depends on disallowed axioms: {sorted(used - leanrun.AXIOMS_OK)}"
        if record:
            self.proofs[lemma.name] = Proof(verdict, proof, aux, self.stmt_hash(lemma, verdict))
            self.save()
        _ = first
        return True, "ok"

    def goals(self, lemma, verdict, tactics="", aux="") -> str:
        bad = self._filter(tactics, aux)
        if bad:
            return bad
        name = leangen.theorem_name(lemma, verdict)
        # `done` fails with "unsolved goals" listing exactly the remaining goals
        marker = "done -- @@goals@@"
        proof = (tactics.strip() + "\n" if tactics.strip() else "") + marker
        body = self.earlier_theorems(lemma) + "\n" + self.theorem_text(lemma, verdict, proof, aux)
        text = self.file(body)
        done_line = text[:text.index(marker)].count("\n") + 1
        res = self.run_lean(text, "Goals")
        goal_msgs = [m for m in res.messages if m.severity == "error" and m.line == done_line]
        res.messages = [m for m in res.messages if not (m.severity == "error" and m.line == done_line)]
        errs = [m for m in res.messages if m.severity == "error"]
        out = []
        if errs:
            out.append("Lean errors:\n" + format_errors(res, text))
        if goal_msgs:
            g = goal_msgs[0].text
            g = g.split("unsolved goals", 1)[1].strip() if "unsolved goals" in g else g
            out.append("Goals:\n" + g)
        elif not errs:
            out.append("no goals (the tactics close the theorem)")
        s = "\n\n".join(out)
        s = s if len(s) < 10000 else s[:10000] + "\n... (truncated: narrow the goal, e.g. with `case`/`show`)"
        self.log_attempt("goals", name, self.theorem_text(lemma, verdict, proof, aux), s)
        return s

    def scratch(self, code: str) -> str:
        bad = self._filter(code)
        if bad:
            return bad
        text = self.file("\n/-! scratch -/\n" + code + "\n")
        res = self.run_lean(text, "Scratch", json_msgs=True)     # keeps `#check` output
        offset = text.count("\n", 0, text.index("/-! scratch -/")) + 1
        msgs = []
        for m in res.messages:
            msgs.append(f"[{m.severity}] line {m.line - offset}: {m.text}" if m.line else f"[{m.severity}] {m.text}")
        s = "\n\n".join(msgs) or "OK (no messages)"
        s = s if len(s) < 20000 else s[:20000] + "\n... (truncated)"
        self.log_attempt("scratch", "scratch", code, s)
        return s

    def add_library_lemma(self, name, statement, proof, lemma: str = "") -> str:
        name = name.strip()
        if not _NAME.match(name):
            return f"REJECTED: `{name}` is not a valid lemma name"
        if any(l.name == name for l in self.library):
            return f"REJECTED: the library already has a lemma `{name}`"
        bad = self._filter(statement, proof)
        if bad:
            return bad
        lem = LibLemma(name, statement, proof, lemma=lemma)
        text = self.file(lem.lean() + f"\n#print axioms {name}\n")
        res = self.run_lean(text, "Lemma")
        if not res.ok:
            msg = "REJECTED, Lean errors:\n" + format_errors(res, text)
            self.log_attempt("lemma", name, lem.lean(), msg)
            return msg
        self.log_attempt("lemma", name, lem.lean(), "LEMMA ADDED")
        ax = leanrun.axioms_report(res.output)
        used = next((v for k, v in ax.items() if k.endswith("." + name)), set())
        if not used <= leanrun.AXIOMS_OK:
            return f"REJECTED: disallowed axioms {sorted(used - leanrun.AXIOMS_OK)}"
        lem.exclusive = res.exclusive
        self.library.append(lem)
        self.save()
        return f"LEMMA ADDED: `{name}` is now in the library." + _rerun_note(res)

    def add_library_definition(self, code: str, lemma: str = "") -> str:
        """Add Lean definitions (`def`, `abbrev`, `structure`, `inductive`, ...) to the library."""
        bad = self._filter(code)
        if bad:
            return bad
        m = re.search(r"^\s*(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+|private\s+|protected\s+)*"
                      r"(?:def|abbrev|structure|inductive|class|instance)\s+([A-Za-z_][\w.']*)", code, re.MULTILINE)
        if not m:
            return "REJECTED: expected Lean definitions (def / abbrev / structure / inductive / instance)"
        if re.search(r"^\s*(theorem|lemma)\b", code, re.MULTILINE):
            return "REJECTED: put theorems in `prove_lemma`, not in `define`"
        name = m.group(1)
        if any(l.name == name for l in self.library):
            return f"REJECTED: the library already has an entry `{name}`"
        entry = LibLemma(name, "", code, "def", lemma=lemma)
        text = self.file(entry.lean())
        res = self.run_lean(text, "Def")
        if not res.ok:
            msg = "REJECTED, Lean errors:\n" + format_errors(res, text)
            self.log_attempt("define", name, code, msg)
            return msg
        self.log_attempt("define", name, code, "DEFINITIONS ADDED")
        entry.exclusive = res.exclusive
        self.library.append(entry)
        self.save()
        return f"DEFINITIONS ADDED (entry `{name}`)." + _rerun_note(res)

    def search_library_many(self, queries) -> str:
        if isinstance(queries, str):
            queries = [queries]
        by_name = {l.name: l for l in self.library}
        out = []
        for q in queries:
            q = q.strip()
            if q in by_name:
                out.append(by_name[q].summary())
            else:
                out.append(f"-- search `{q}`:\n" + self.search_library(q)
                           + f"\n-- in the Taminator core and helper library:\n" + search_helpers(q))
        s = "\n\n".join(out) or "no match"
        return s if len(s) <= 12000 else s[:12000] + "\n... (truncated: use more specific queries)"

    def search_library(self, query: str) -> str:
        words = [w.lower() for w in query.split()]
        hits = [l for l in self.library
                if all(w in (l.name + " " + l.statement + " " + (l.proof if l.carries_defs else "")).lower()
                       for w in words)]
        return "\n\n".join(l.summary() for l in hits) or "no match"

    def get_proofs(self, names) -> str:
        """The full source of library entries (theorems with their proofs, or definitions)
        and of accepted main theorems (e.g. `aliveness_verified`)."""
        if isinstance(names, str):
            names = [names]
        by_name = {l.name: l.lean() for l in self.library}
        for l in self.thy.lemmas:
            p = self.proofs.get(l.name)
            if p and p.stmt_hash == self.stmt_hash(l, p.verdict):
                by_name[leangen.theorem_name(l, p.verdict)] = self.theorem_text(l, p.verdict, p.proof, p.aux)
        out = [by_name[n.strip()].rstrip() if n.strip() in by_name else f"-- no library entry or proved theorem `{n}`"
               for n in names]
        s = "\n\n".join(out) or "no names given"
        return s if len(s) <= 12000 else s[:12000] + "\n... (truncated: ask for fewer names)"

    def _rejected(self, label: str | None = None):
        """Rejected `prove_lemma` / `define` / `check` submissions in `attempts/` (all, or those
        for `label`): (number, kind, label, Lean text, Lean's answer)."""
        for f in (self.dir / "attempts").glob("*.lean"):
            m = re.fullmatch(r"(\d+)_(lemma|define|check)_(.*)\.lean", f.name)
            if not m or label is not None and m.group(3) != label:
                continue
            text, _, resp = f.read_text().rpartition("\n\n/- RESPONSE:\n")
            resp = resp.removesuffix("\n").removesuffix("-/").strip()
            if not resp.startswith(("LEMMA ADDED", "DEFINITIONS ADDED", "ACCEPTED")):
                yield int(m.group(1)), m.group(2), m.group(3), text, resp

    def rejected_attempts(self, name: str) -> list[tuple[int, str, str, str]]:
        """Rejected `prove_lemma` / `define` / `check` submissions for `name`, newest first:
        (number, kind, Lean text, Lean's answer), from `attempts/`."""
        label = re.sub(r"[^A-Za-z0-9_]", "_", name.strip())[:60]
        return sorted(((n, k, t, r) for n, k, _, t, r in self._rejected(label)), key=lambda a: -a[0])

    def rejected_since(self, first: int) -> list[tuple[str, int]]:
        """Names with rejected submissions numbered above `first`, with their counts, latest first."""
        atts = sorted((a for a in self._rejected() if a[0] > first), key=lambda a: -a[0])
        return list(Counter(a[2] for a in atts).items())

    def failed_attempts(self, name: str, attempt: int | None = None) -> str:
        """The rejected attempts for `name`: one line each, latest first, then the latest
        attempt in full; or attempt number `attempt` in full."""
        atts = self.rejected_attempts(name)
        if not atts:
            return f"no rejected attempts for `{name}`"

        def full(a):
            return (f"#{a[0]} {a[1]}:\n```lean\n{a[2][:4000]}\n```\nLean's answer:\n{a[3][:2000]}")
        if attempt is not None:
            hit = [a for a in atts if a[0] == attempt]
            return full(hit[0]) if hit else f"no rejected attempt #{attempt} for `{name}`"
        index = [f"#{n} {k:6s} {error_headline(r)}" for n, k, _, r in atts[:30]]
        if len(atts) > 30:
            index.append(f"... {len(atts) - 30} older rejected attempts: ask with `attempt=`")
        return "\n".join(index) + "\n\nLatest in full:\n" + full(atts[0])

    # ---------------------------------------------------------------- prompt
    def theory_view(self, lemma) -> str:
        """The generated theory as shown to the agent: without comments (the Tamarin source
        they repeat), and without the definitions of the lemmas after `lemma`."""
        text = strip_comments(self.prelude)
        names = [l.name for l in self.thy.lemmas if l.quant != "msr"]
        later = names[names.index(lemma.name) + 1:] if lemma.name in names else []
        for n in later:
            text = re.sub(rf"(?ms)^def lemma_{re.escape(leangen.lean_ident(n))} : Formula :=\n.*?(?=^def |\Z)", "", text)
        text = re.sub(r"\n{3,}", "\n\n", text).strip()
        if later:
            text += "\n\n-- (the definitions of the later lemmas " + ", ".join(
                f"`lemma_{leangen.lean_ident(n)}`" for n in later) + " are not shown)"
        return text

    def reused(self) -> set:
        """Names of library theorems used by a lemma other than the one they were added for:
        by its accepted proof or by library entries added for it."""
        users = [(e.lemma, identifiers(e.statement + "\n" + e.proof)) for e in self.library]
        users += [(l, identifiers(p.proof + "\n" + p.aux)) for l, p in self.proofs.items()]
        out = set()
        for e in self.library:
            if e.kind != "def" and any(u != e.lemma and e.name in ids for u, ids in users):
                out.add(e.name)
        return out

    def library_view(self, lemma) -> str:
        """Definitions in full (without comments); theorems with their statement if reused by
        another lemma or added for `lemma`, otherwise by name only."""
        reused = self.reused()
        shown, hidden = [], {}
        for e in self.library:
            if e.carries_defs:
                shown.append(strip_comments(e.lean()).strip())
            elif e.name in reused or e.lemma == lemma.name:
                shown.append(e.summary())
            else:
                hidden.setdefault(e.lemma or "?", []).append(e.name)
        out = "\n\n".join(shown)
        if hidden:
            out += ("\n\n-- Further library theorems, by name only (statements: `search_lemmas`; proofs: "
                    "`get_proof`), grouped by the lemma they were added for:\n"
                    + "\n".join(f"-- {k}: {', '.join(v)}" for k, v in hidden.items()))
        return out.strip() or "(empty)"

    def task_prompt(self, lemma) -> str:
        cands = "\n".join(f"theorem {leangen.theorem_name(lemma, v)} : {leangen.statement(self.thy, lemma, v)}"
                          for v in ("verified", "falsified"))
        earlier = [l for l in self.thy.lemmas[:self.thy.lemmas.index(lemma)] if l.name in self.proofs]
        earlier_txt = "\n".join(f"- {leangen.theorem_name(l, self.proofs[l.name].verdict)} : "
                                f"{leangen.statement(self.thy, l, self.proofs[l.name].verdict)}" for l in earlier)
        imports = ", ".join(f"`{l}`" for l in leangen.imports(self.thy).splitlines())
        return (f"Generated Lean theory of `{self.spthy.name}` (namespace `{self.ns}`, after {imports} and "
                f"`open TamarinLib`):\n```lean\n{self.theory_view(lemma)}\n```\n\n"
                f"Lemma to decide: `{lemma.name}` ({lemma.quant}):\n  \"{' '.join(lemma.src.split())}\"\n\n"
                + (f"This is not a trace property: `thy.MSR` (`TamarinLib/Core/Theory.lean`) is `Rule.MSR` "
                   f"(`MSR1 ∧ MSR2 ∧ MSR3`, `TamarinLib/Core/Rules.lean`) for `thy.protocol`, the protocol "
                   f"and adversary rules.\n\n" if lemma.quant == "msr" else "")
                + f"Candidate theorems (prove exactly one):\n```lean\n{cands}\n```\n\n"
                f"Theorems already proved for earlier lemmas (usable by name):\n{earlier_txt or '(none)'}\n\n"
                f"Lemma library of this theory (in this order, before your proof; definitions in full, "
                f"theorems by statement or by name; reuse and extend it):\n```lean\n{self.library_view(lemma)}\n```\n")

    # ---------------------------------------------------------------- certificate
    def decided(self) -> list:
        """(lemma, verdict, proof, aux) of the lemmas whose stored proof has the current statement."""
        out = []
        for l in self.thy.lemmas:
            p = self.proofs.get(l.name)
            if p and p.stmt_hash == self.stmt_hash(l, p.verdict):
                out.append((l, p.verdict, p.proof, p.aux))
        return out

    def certificate(self) -> tuple[str, dict]:
        """All accepted proofs in one file; returns (text, lemma -> verdict)."""
        proofs = self.decided()
        return certificate.certificate_text(self.thy, self.library, proofs), {l.name: v for l, v, _, _ in proofs}

    def check_certificate(self, simple: bool = False) -> tuple[bool, dict, str]:
        proofs = self.decided()
        with leanjobs.SLOTS.take(exclusive=True), leanjobs.Watchdog(leanjobs.MEMORY_MB) as dog:
            ok, msg, res = certificate.check(self.thy, self.library, proofs, self.dir, dog.lean_mb, dog.watch,
                                             simple=simple)
        if res is not None and not res.ok:
            msg = format_errors(res, certificate.certificate_text(self.thy, self.library, proofs))
            if dog.out_of_memory(res):
                msg += "\n\n" + leanjobs.MEMORY_HINT.format(gb=leanjobs.MEMORY_MB / 1024)
        return ok, {l.name: v for l, v, _, _ in proofs}, msg
