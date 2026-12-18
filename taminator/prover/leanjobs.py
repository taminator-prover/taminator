"""Lean job scheduler.
Not trusted: this only decides when to run Lean jobs, and whether to stop them."""
from __future__ import annotations

import os
import signal
import subprocess
import threading
import time
from contextlib import contextmanager
from dataclasses import dataclass, fields
from pathlib import Path

from ..trusted import leanrun
from ..trusted.leanrun import LeanMsg, LeanResult

# Lean's memory in MB, shared by up to JOBS processes at a time.
# Runs that exceed it are retried sequentially.
MEMORY_MB = (int(float(os.environ.get("TAMINATOR_LEAN_MEMORY_GB", 0)) * 1024)
             or int(0.8 * os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES") / 2**20))
JOBS = max(1, int(os.environ.get("TAMINATOR_LEAN_JOBS", 3)))
EXCLUSIVE_TIMEOUT = 1800

MEMORY_HINT = (
    "Lean ran out of memory ({gb:.3g} GB), although it was the only Lean process running. Raising "
    "maxHeartbeats or maxRecDepth does not help. Find the computation that needs the memory "
    "(measure parts of the proof in `scratch`) and make it smaller. For example, if a `decide` "
    "evaluates a run, leave out steps the lemma does not need, or build the run in segments, each "
    "proved from the previous one.")
RERUN_NOTE = ("Lean ran out of memory ({gb:.3g} GB, shared by the parallel Lean runs): "
              "this run was stopped and rerun alone.")


@dataclass
class JobResult(LeanResult):
    out_of_memory: bool = False
    exclusive: bool = False         # Lean ran alone


class Slots:
    """`n` slots for Lean processes, first come, first served. An exclusive run takes all `n`."""

    def __init__(self, n: int):
        self.n, self.free, self.queue = n, n, []
        self.cond = threading.Condition()

    @contextmanager
    def take(self, exclusive: bool = False):
        need, me = (self.n if exclusive else 1), object()
        with self.cond:
            self.queue.append(me)
            self.cond.wait_for(lambda: self.queue[0] is me and self.free >= need)
            self.queue.pop(0)
            self.free -= need
            self.cond.notify_all()
        try:
            yield
        finally:
            with self.cond:
                self.free += need
                self.cond.notify_all()


SLOTS = Slots(JOBS)


def group_rss_mb(pgid: int) -> int:
    """Resident memory of a process group, in MB."""
    out = subprocess.run(["ps", "-A", "-o", "pgid=,rss="], capture_output=True, text=True).stdout
    return sum(int(r) for g, r in (l.split() for l in out.splitlines() if l.strip()) if int(g) == pgid) // 1024


class Watchdog:
    """Kills a Lean run when its memory exceeds `limit_mb`."""

    def __init__(self, limit_mb: int):
        self.limit_mb, self.lean_mb = limit_mb, int(0.9 * limit_mb)
        self.killed, self.done = threading.Event(), threading.Event()

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.done.set()

    def watch(self, proc: subprocess.Popen):
        threading.Thread(target=self._watch, args=(proc,), daemon=True).start()

    def _watch(self, proc):
        while not self.done.wait(1.0):
            if group_rss_mb(proc.pid) > self.limit_mb:     # Lean runs in its own process group
                self.stop(proc.pid)
                return

    def stop(self, pgid: int):
        if self.killed.is_set():
            return
        self.killed.set()
        try:
            os.killpg(pgid, signal.SIGKILL)
        except ProcessLookupError:
            self.killed.clear()

    def out_of_memory(self, res: LeanResult) -> bool:
        return self.killed.is_set() or "excessive memory consumption" in res.output


class Pool:
    """Kills parallel Lean runs when their combined memory exceeds `limit_mb`."""

    def __init__(self, limit_mb: int):
        self.limit_mb, self.runs, self.lock, self.thread = limit_mb, {}, threading.Lock(), None

    def job(self) -> PoolRun:
        return PoolRun(self)

    def _watch(self):
        while True:
            time.sleep(1.0)
            with self.lock:
                runs = dict(self.runs)
            if runs and sum(group_rss_mb(g) for g in runs) > self.limit_mb:
                for pgid, dog in runs.items():
                    dog.stop(pgid)


class PoolRun(Watchdog):
    def __init__(self, pool: Pool):
        super().__init__(pool.limit_mb)
        self.pool = pool

    def watch(self, proc: subprocess.Popen):
        with self.pool.lock:
            self.pool.runs[proc.pid] = self
            if self.pool.thread is None:
                self.pool.thread = threading.Thread(target=self.pool._watch, daemon=True)
                self.pool.thread.start()

    def __exit__(self, *exc):
        super().__exit__(*exc)
        with self.pool.lock:
            self.pool.runs = {g: d for g, d in self.pool.runs.items() if d is not self}


POOL = Pool(MEMORY_MB)


def run(text: str, workdir: Path, name: str = "Check", timeout: int | None = 1200, exclusive: bool = False,
        one_thread: bool = False, **kw) -> JobResult:
    res = _run_once(text, workdir, name, timeout, exclusive, one_thread, kw)
    if res.out_of_memory and not exclusive:
        exclusive = True
        res = _run_once(text, workdir, name, timeout and max(timeout, EXCLUSIVE_TIMEOUT), True, True, kw)
        res.messages.insert(0, LeanMsg(0, 0, "info", RERUN_NOTE.format(gb=MEMORY_MB / 1024)))
    if res.out_of_memory:
        res.messages.append(LeanMsg(0, 0, "error", MEMORY_HINT.format(gb=MEMORY_MB / 1024)))
    res.exclusive = exclusive
    return res


def _run_once(text, workdir, name, timeout, exclusive, one_thread, kw) -> JobResult:
    with SLOTS.take(exclusive), (Watchdog(MEMORY_MB) if exclusive else POOL.job()) as dog:
        res = leanrun.run_lean(text, workdir, name, timeout=timeout, memory_mb=dog.lean_mb,
                               one_thread=exclusive or one_thread, on_start=dog.watch, **kw)
    return JobResult(**{f.name: getattr(res, f.name) for f in fields(res)}, out_of_memory=dog.out_of_memory(res))
