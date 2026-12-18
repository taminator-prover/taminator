from __future__ import annotations

import json
import os
import time
from collections import defaultdict
from pathlib import Path

WORKSPACE = os.environ.get("TAMINATOR_DIR", ".taminator")


def path_for(spthy: Path) -> Path:
    p = Path(spthy).resolve()
    return p.parent / WORKSPACE / p.stem / "journal.jsonl"


def record(spthy: Path, op: str, **fields) -> None:
    entry = {"time": time.strftime("%Y-%m-%dT%H:%M:%S"), "op": op, "file": Path(spthy).name, **fields}
    if "cost" in entry:
        entry["cost"] = round(float(entry["cost"] or 0.0), 4)
    try:
        p = path_for(spthy)
        p.parent.mkdir(parents=True, exist_ok=True)
        with open(p, "a") as f:
            f.write(json.dumps(entry) + "\n")
            f.flush()
            os.fsync(f.fileno())
    except OSError:
        pass


def read(spthy: Path) -> list[dict]:
    out = []
    try:
        for line in path_for(spthy).read_text().splitlines():
            try:
                out.append(json.loads(line))
            except json.JSONDecodeError:
                pass
    except OSError:
        pass
    return out


def totals(entries: list[dict]) -> dict:
    today = time.strftime("%Y-%m-%d")
    month = today[:7]
    by_op, by_lemma = defaultdict(float), defaultdict(float)
    t = {"all": 0.0, "today": 0.0, "month": 0.0}
    for e in entries:
        c = e.get("cost") or 0.0
        t["all"] += c
        t["today"] += c if e.get("time", "").startswith(today) else 0.0
        t["month"] += c if e.get("time", "").startswith(month) else 0.0
        by_op[e.get("op", "?")] += c
        if e.get("lemma"):
            by_lemma[f"{e.get('theory', e.get('file'))}/{e['lemma']}"] += c
    r = lambda d: {k: round(v, 4) for k, v in sorted(d.items(), key=lambda kv: -kv[1])}
    return {**{k: round(v, 4) for k, v in t.items()}, "by_op": r(by_op), "by_lemma": r(by_lemma)}
