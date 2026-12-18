"""Command line interface.

  taminator parse   F.spthy            parse and show the theory summary
  taminator gen     F.spthy [-o OUT]   write the Lean proof obligations (with `sorry`)
  taminator prove   F.spthy [--lemma L ...] [--model M] [--effort E] [--max-requests N]
  taminator status  F.spthy            check the certificate (no LLM)
  taminator journal F.spthy            the cost journal (operations and their costs) with totals
  taminator tamarin F.spthy            run tamarin-prover --prove for comparison
"""
from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

import yaml

from ..prover import journal
from ..prover.obligations import LibraryBuildError, obligations_file
from ..trusted.spthy import SpthyError, parse_file
from .display import describe_rule


def cmd_parse(a):
    thy = parse_file(a.file)
    print(f"theory {thy.name}")
    print(f"  builtins: {', '.join(thy.builtins) or '-'}")
    print(f"  functions: {', '.join(f'{f.name}/{f.arity}' for f in thy.functions) or '-'}")
    print(f"  equations: {len(thy.equations)}  rules: {len(thy.rules)}  restrictions: {len(thy.restrictions)}")
    for r in thy.rules:
        print("  " + describe_rule(r))
    for l in thy.lemmas:
        print(f"  lemma {l.name} ({l.quant})")


def cmd_gen(a):
    thy = parse_file(a.file)
    text = obligations_file(thy)
    if a.output:
        Path(a.output).write_text(text)
        print(f"wrote {a.output}")
    else:
        print(text)


def tamarin_results(path: Path, timeout: int = 600) -> dict:
    exe = shutil.which("tamarin-prover")
    if not exe:
        raise SystemExit("tamarin-prover not found")
    p = subprocess.run([exe, "--prove", str(path)], capture_output=True, text=True, timeout=timeout)
    out = p.stdout + p.stderr
    res = {}
    for m in re.finditer(r"^\s*(\w+) \((all-traces|exists-trace)\): (verified|falsified|analysis incomplete)",
                       out, re.MULTILINE):
        res[m.group(1)] = m.group(3)
    return res


def cmd_tamarin(a):
    for k, v in tamarin_results(Path(a.file)).items():
        print(f"  {k}: {v}")


def table(ws, verdicts: dict, tamarin: dict | None, extra: dict | None = None):
    print(f"\n{'lemma':40} {'kind':13} {'Taminator':10}" + (" Tamarin" if tamarin is not None else ""))
    for l in ws.thy.lemmas:
        v = verdicts.get(l.name, "unproved")
        line = f"{l.name:40} {l.quant:13} {v:10}"
        if tamarin is not None:
            t = tamarin.get(l.name, "-" if l.quant == "msr" else "?")
            line += f" {t}" + ("" if v == "unproved" or t == v or l.quant == "msr" else "   <-- DISAGREEMENT")
        if extra and l.name in extra:
            line += f"   ({extra[l.name]})"
        print(line)


def cmd_status(a):
    from ..prover.obligations import Workspace
    ws = Workspace(Path(a.file))
    t0 = time.time()
    ok, verdicts, msg = ws.check_certificate(simple=not a.comparator)
    record_check(ws, verdicts, "comparator" if a.comparator else "simple", ok, time.time() - t0)
    if a.json:
        print(json.dumps({"certificate_ok": ok, "verdicts": verdicts if ok else {},
                          "message": "" if ok else msg[-3000:]}))
        return
    print(f"certificate {ws.dir / 'Certificate.lean'}: " + ("checked ✓" if ok else f"FAILED\n{msg}"))
    table(ws, verdicts if ok else {}, tamarin_results(Path(a.file)) if a.compare else None)


def prove(a, Status):
    """Prove the lemmas selected by `a`, showing progress with `Status` (a `LiveStatus` class).
    Returns the workspace, a note per lemma, the total cost and the status object."""
    from ..prover.agent import LLMConfig, resolve_model
    from ..prover.obligations import Workspace
    from .live import DEFAULT_SUMMARY_MODEL
    ws = Workspace(Path(a.file), msr=a.msr)
    todo = [l for l in ws.thy.lemmas if (a.msr and l.quant == "msr") or not a.lemma or l.name in a.lemma]
    # the MSR check first (later proofs may use it), then exists-trace lemmas (explicit
    # executions: the most attainable proofs), with a double share of the remaining budget and time
    todo.sort(key=lambda l: (l.quant != "msr", l.quant != "exists-trace"))
    missing = set(a.lemma or []) - {l.name for l in ws.thy.lemmas}
    if missing:
        raise SystemExit(f"unknown lemma(s): {', '.join(sorted(missing))}")
    summary_model = None if a.no_summary else \
        (a.summary_model or os.environ.get("TAMINATOR_SUMMARY_MODEL") or DEFAULT_SUMMARY_MODEL)
    with Status(ws.thy.name, resolve_model(a.model), [l.name for l in todo], summary_model,
                log_file=ws.dir / "prove.log") as live:
        cfg = LLMConfig(model=a.model, effort=a.effort, request_limit=a.max_requests, log=live.log,
                        shorten_at=a.shorten_at, session_room=a.session_room, progress=live.progress)
        try:
            info, spent = _prove_all(a, ws, todo, cfg, live)
        finally:
            if live.summary_cost:
                journal.record(ws.spthy, "progress notes", theory=ws.thy.name, model=summary_model,
                               cost=live.summary_cost)
    return ws, info, spent, live


def cmd_prove(a):
    from ..prover.agent import resolve_model
    from .live import LiveStatus
    seen = len(journal.read(Path(a.file)))
    ws, info, spent, live = prove(a, LiveStatus)
    log = lambda s: print(time.strftime("%H:%M:%S ") + s, flush=True)
    if a.budget_usd is not None or a.time_limit is not None or a.budget_per_lemma is not None:
        log(f"total: ${spent:.2f} (estimated from token usage), {time.time() - live.start:.0f}s")
    t0 = time.time()
    check = "comparator" if a.comparator else "simple"
    ok, verdicts, msg = ws.check_certificate(simple=not a.comparator)
    print(f"\ncertificate {ws.dir / 'Certificate.lean'} ({check} check): "
          + ("checked ✓" if ok else f"FAILED\n{msg}"))
    print(f"model: {resolve_model(a.model)}")
    table(ws, verdicts if ok else {}, tamarin_results(Path(a.file)) if a.compare else None, info)
    entries = journal.read(Path(a.file))[seen:]
    write_results(ws, resolve_model(a.model), a.effort, info, verdicts, check, ok, live.start,
                  time.time() - t0, entries)


def certificate_checks(old, check, ok, seconds) -> dict:
    """The certificate checks for `results.yaml` (`simple`, `comparator`), with the result and time
    of `check` updated."""
    c = old if isinstance(old, dict) else {}      # earlier versions: one string
    c |= {check: "checked" if ok else "failed", f"{check}_seconds": round(seconds)}
    return {k: c[k] for k in ("simple", "simple_seconds", "comparator", "comparator_seconds") if k in c}


def record_check(ws, verdicts, check, ok, seconds):
    """Records a check by `status` in `results.yaml`, if there is one, with the verdicts of the
    checked certificate."""
    path = ws.dir / "results.yaml"
    if not path.exists():
        return
    r = yaml.safe_load(path.read_text())
    r["certificate"] = certificate_checks(r.get("certificate"), check, ok, seconds)
    r.pop("certificate_seconds", None)
    for name, x in r.get("lemmas", {}).items():
        x["verdict"] = verdicts.get(name, "unproved")
    path.write_text(yaml.safe_dump(r, sort_keys=False, allow_unicode=True))


def write_results(ws, model, effort, info, verdicts, check, ok, start, check_seconds, entries):
    """`results.yaml` next to the certificate: per lemma, the verdict in the certificate and what
    proving it took (from the journal), added up over all runs, and the certificate checks."""
    path = ws.dir / "results.yaml"
    old = yaml.safe_load(path.read_text()) if path.exists() else {}
    lemmas = old.get("lemmas", {})
    for name in info:
        mine = [e for e in entries if e.get("op") == "prove" and e.get("lemma") == name]
        x = lemmas.get(name, {})
        tokens = x.get("tokens", {})
        lemmas[name] = {"cost": round(x.get("cost", 0) + sum(e.get("cost") or 0 for e in mine), 2),
                        "requests": x.get("requests", 0) + sum(e.get("requests") or 0 for e in mine),
                        "checks": x.get("checks", 0) + sum(e.get("checks") or 0 for e in mine),
                        **{k: x.get(k, 0) + sum(e.get(k) or 0 for e in mine) for k in ("sessions", "blocks", "retries")},
                        "seconds": x.get("seconds", 0) + round(sum(e.get("seconds") or 0 for e in mine)),
                        "tokens": {k: tokens.get(k, 0) + sum((e.get("tokens") or [0, 0, 0])[i] for e in mine)
                                   for i, k in enumerate(("input", "cached", "output"))}}
    path.write_text(yaml.safe_dump({
        "theory": ws.thy.name, "model": model, "effort": effort, "runs": old.get("runs", 0) + 1,
        "started": old.get("started", time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(start))),
        "seconds": old.get("seconds", 0) + round(time.time() - start),
        "cost": round(old.get("cost", 0) + sum(e.get("cost") or 0 for e in entries), 2),
        "certificate": certificate_checks({}, check, ok, check_seconds),
        "lemmas": {name: {"verdict": verdicts.get(name, "unproved"), **{k: v for k, v in x.items() if k != "verdict"}}
                   for name, x in lemmas.items()}}, sort_keys=False, allow_unicode=True))


def _prove_all(a, ws, todo, cfg, live):
    from ..prover.agent import prove_lemma_with_llm
    log = live.log
    weight = lambda l: 2.0 if l.quant == "exists-trace" else 1.0
    start, spent = time.time(), 0.0
    info = {}
    for l in todo:
        live.begin(l.name)
        cached = ws.proofs.get(l.name)
        if cached and not a.force:
            log(f"[{l.name}] re-checking the cached proof")
        if cached and cached.stmt_hash == ws.stmt_hash(l, cached.verdict) and not a.force:
            ok, _ = ws.check(l, cached.verdict, cached.proof, cached.aux, record=False)
            if ok:
                log(f"[{l.name}] cached proof re-checked: {cached.verdict}")
                info[l.name] = "cached"
                live.finish(l.name, "cached", cached.verdict)
                continue
            log(f"[{l.name}] cached proof no longer checks; re-proving")
        if a.force:
            ws.proofs.pop(l.name, None)
        rest = todo[todo.index(l):]
        share = weight(l) / sum(weight(x) for x in rest)
        if a.budget_usd is not None:
            cfg.budget_usd = max(0.0, (a.budget_usd - spent) * share)
        if a.budget_per_lemma is not None:
            cfg.budget_usd = a.budget_per_lemma if cfg.budget_usd is None else min(cfg.budget_usd, a.budget_per_lemma)
        if a.time_limit is not None:
            remaining = a.time_limit - (time.time() - start)
            cfg.deadline = time.time() + max(0.0, remaining * share)
        if (cfg.budget_usd is not None and cfg.budget_usd < 0.01) or \
                (cfg.deadline is not None and cfg.deadline - time.time() < 5):
            log(f"[{l.name}] skipped: budget or time exhausted")
            info[l.name] = "skipped"
            live.finish(l.name, "skipped")
            continue
        log(f"[{l.name}] allotted " + (f"${cfg.budget_usd:.2f}" if cfg.budget_usd is not None else "no cost cap")
            + (f", {cfg.deadline - time.time():.0f}s" if cfg.deadline else ""))
        t0 = time.time()
        try:
            d = prove_lemma_with_llm(ws, l, cfg)
        except BaseException:
            st = live.lemmas[l.name]      # stopped (Ctrl-C) or crashed: still paid
            journal.record(ws.spthy, "prove", theory=ws.thy.name, lemma=l.name, quant=l.quant, model=live.model,
                           effort=cfg.effort, outcome="stopped", cost=st.cost, requests=st.requests,
                           tokens=list(st.tokens), seconds=round(time.time() - t0, 1))
            raise
        spent += d.cost
        info[l.name] = f"{d.attempts} checks, {d.requests} requests, ${d.cost:.2f}, {time.time() - t0:.0f}s"
        log(f"[{l.name}] result: {d.verdict} — {d.summary}")
        live.finish(l.name, d.verdict if d.verdict in ("verified", "falsified") else "unproved")
        journal.record(ws.spthy, "prove", theory=ws.thy.name, lemma=l.name, quant=l.quant, model=live.model,
                       effort=cfg.effort, outcome=d.verdict, cost=d.cost, requests=d.requests,
                       tokens=list(d.tokens), checks=d.attempts, sessions=d.session, blocks=d.blocks,
                       retries=d.retries, seconds=round(time.time() - t0, 1))
    return info, spent


def cmd_journal(a):
    entries = journal.read(Path(a.file))
    tot = journal.totals(entries)
    if a.json:
        print(json.dumps({"path": str(journal.path_for(Path(a.file))), "entries": entries, "totals": tot}))
        return
    for e in entries[-a.last:]:
        what = e.get("lemma") or ""
        print(f"{e['time'].replace('T', ' ')}  {e['op']:<15} {e.get('theory') or e.get('file', ''):<14} {what:<32} "
              f"{str(e.get('outcome', '')):<10} ${e.get('cost', 0):>7.2f}")
    print(f"\ntotal ${tot['all']:.2f} · this month ${tot['month']:.2f} · today ${tot['today']:.2f}   "
          f"({journal.path_for(Path(a.file))})")


def load_key_file():
    """Read OPENAI_API_KEY from `.openai_key` in the project root if it is not set."""
    import os
    f = Path(__file__).resolve().parents[2] / ".openai_key"
    if not os.environ.get("OPENAI_API_KEY") and f.exists():
        os.environ["OPENAI_API_KEY"] = f.read_text().strip()


def main(argv=None):
    load_key_file()
    ap = argparse.ArgumentParser(prog="taminator", description="Tamarin lemmas as Lean proof obligations, proved by an LLM")
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("parse"); p.add_argument("file"); p.set_defaults(fn=cmd_parse)
    p = sub.add_parser("gen"); p.add_argument("file"); p.add_argument("-o", "--output"); p.set_defaults(fn=cmd_gen)
    p = sub.add_parser("tamarin"); p.add_argument("file"); p.set_defaults(fn=cmd_tamarin)
    p = sub.add_parser("journal", help="the theory's cost journal, with totals"); p.add_argument("file")
    p.add_argument("--json", action="store_true"); p.add_argument("--last", type=int, default=40)
    p.set_defaults(fn=cmd_journal)
    p = sub.add_parser("status"); p.add_argument("file")
    p.add_argument("--comparator", action="store_true",
                   help="check the certificate with `lake comparator --paranoid` in a sandbox, instead of "
                        "compiling it with `#print axioms`")
    p.add_argument("--simple-checker", action="store_true", help=argparse.SUPPRESS)
    p.add_argument("--compare", action="store_true", help="compare with tamarin-prover --prove")
    p.add_argument("--json", action="store_true")
    p.set_defaults(fn=cmd_status)
    p = sub.add_parser("prove"); p.add_argument("file")
    p.add_argument("--comparator", action="store_true",
                   help="check the certificate with `lake comparator --paranoid` in a sandbox, instead of "
                        "compiling it with `#print axioms`")
    p.add_argument("--simple-checker", action="store_true", help=argparse.SUPPRESS)
    p.add_argument("--lemma", nargs="*", help="only these lemmas")
    p.add_argument("--msr", action="store_true",
                   help="first prove that the protocol rules satisfy the MSR conditions (pseudo-lemma `MSR`)")
    p.add_argument("--model", help="PydanticAI model name (default: $TAMINATOR_MODEL or openai:gpt-6.2-sol)")
    p.add_argument("--effort", default="high", help="reasoning effort (low/medium/high/xhigh)")
    p.add_argument("--max-requests", type=int, help="LLM request limit per session (default: none)")
    p.add_argument("--shorten-at", type=int, default=200_000, help="input tokens before older messages are shortened")
    p.add_argument("--session-room", type=int, default=100_000,
                   help="a new session starts above max(task prompt + this, 272k) tokens")
    p.add_argument("--force", action="store_true", help="ignore cached proofs")
    p.add_argument("--budget-usd", type=float, help="total LLM cost cap (estimated from token usage)")
    p.add_argument("--time-limit", type=float, help="total wall-clock limit in seconds")
    p.add_argument("--budget-per-lemma", type=float, help="LLM cost cap per lemma (estimated from token usage)")
    p.add_argument("--compare", action="store_true", help="compare with tamarin-prover --prove")
    p.add_argument("--summary-model", help="model for the progress notes every ~2 min "
                   "(default: $TAMINATOR_SUMMARY_MODEL or openai:gpt-5.4-mini)")
    p.add_argument("--no-summary", action="store_true", help="no LLM progress notes")
    p.set_defaults(fn=cmd_prove)
    a = ap.parse_args(argv)
    machine = getattr(a, "json", False)
    from .logo import show
    if not machine:
        show(tagline="\x1b[2mTamarin lemmata, proven in Lean by an LLM\x1b[0m")
    try:
        a.fn(a)
    except SpthyError as e:
        if machine:
            print(json.dumps({"error": f"parse error: {e}", "line": e.line}))
        else:
            print(f"{a.file}: parse error: {e}", file=sys.stderr)
        sys.exit(1)
    except LibraryBuildError as e:
        print(f"{a.file}: {e}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
