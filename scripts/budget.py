"""Non-resident Linux admission check for this worktree only.

No process is launched, stopped, or signalled here. Before launching a job,
reserve its estimated peak against the PID of the foreground shell that will
wait for it. Reserve before entering any other launcher or waiting on a lock.
Use 'adopt' only to inventory processes already running at handover.
"""
from __future__ import annotations

import argparse
import fcntl
import json
import os
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
TEMP = ROOT / ".lake" / "tmp"
PROCS = Path("/proc")
RAM, HEADROOM, SLOTS = 140, 100, 3
MAX_RESERVATION = 120  # unchanged per-claim bound
GB = 1024**2  # kernel counters below are in KiB


def counter(path, key):
    with path.open() as f:
        return int(next(line.split()[1] for line in f if line.startswith(key + ":")))


def snapshot():
    """List the project processes and any of their descendants using another cwd."""
    members, parents, start, fallback = set(), {}, {}, {}
    for d in PROCS.iterdir():
        if not d.name.isdecimal():
            continue
        try:
            if d.stat().st_uid != os.getuid():
                continue
            # comm may contain parentheses or spaces.
            info = (d / "stat").read_text().rsplit(")", 1)[1].split()
            if info[0] == "Z":
                continue
            pid = int(d.name)
            start[pid] = int(info[19])
            parents[pid] = int(info[1])
            fallback[pid] = int(info[21]) * os.sysconf("SC_PAGE_SIZE") // 1024
            if (d / "cwd").resolve(strict=True).is_relative_to(ROOT):
                members.add(pid)
        except (OSError, IndexError):
            continue
    members = descendants(members, parents)
    cost = {}
    for pid in members:
        try:
            cost[pid] = counter(PROCS / str(pid) / "smaps_rollup", "Pss") / GB
        except (OSError, StopIteration):
            cost[pid] = fallback[pid] / GB
    return start, parents, cost, counter(PROCS / "meminfo", "MemAvailable") / GB


def descendants(roots, parents):
    matching = set(roots)
    while True:
        delta = {k for k, parent in parents.items() if parent in matching} - matching
        if not delta:
            return matching
        matching |= delta


def usage(jobs, snap, report=True):
    start, parents, cost, avail = snap
    busy = set()
    slots, padding = 0, 0.0
    for name in list(jobs):
        row = jobs[name]
        roots = [pid for pid, stamp in row["roots"] if start.get(pid) == stamp]
        if not roots:
            del jobs[name]
            continue
        members = descendants(roots, parents)
        if busy.intersection(members):
            raise ValueError("overlapping reservations including " + name)
        busy.update(members)
        current = sum(cost.get(pid, 0) for pid in members)
        slots += row["slots"]
        padding += max(0, row["peak"] - current)
        if report:
            print(f"{name:19} {current:6.2f} GiB   peak {row['peak']:2}   "
                  f"large {row['slots']}   root {roots}")
    total = sum(cost.values())
    others = sum(c for pid, c in cost.items() if pid not in busy)
    if report:
        print(f"project PSS {total:.2f} (outside reservations {others:.2f}), "
              f"MemAvailable {avail:.2f} GiB")
        print(f"projected {total+padding:.2f}/{RAM}, free {avail-padding:.2f}/{HEADROOM} GiB, "
              f"large {slots}/{SLOTS}")
    return slots, total + padding, avail - padding, others


def allowed(u):
    n, used, free, unassigned = u
    return n <= SLOTS and used <= RAM and free >= HEADROOM and unassigned < 3


def stopped_lake(pid):
    proc = PROCS / str(pid)
    return ((proc / "stat").read_text().rsplit(")", 1)[1].split()[0] == "T"
            and (proc / "comm").read_text().strip() == "lake"
            and (proc / "cwd").resolve(strict=True) == ROOT)


def replace_paused(jobs, snap, name, pid, peak, slots, check=stopped_lake):
    """Resize a reservation only for a paused Lake with no live children.

    This function sends no signals. A paused job has to acquire its full
    budget *before* the dispatcher can be resumed. The original entry
    stays on disk unless the new estimate fits.
    """
    start, parents, cost, _ = snap
    if (pid not in cost or jobs.get(name, {}).get("roots") != [[pid, start[pid]]]
            or not check(pid) or descendants({pid}, parents) != {pid}):
        raise ValueError("require original paused single Lake and no live children")
    if not slots and (peak != 1 or cost[pid] > 1):
        raise ValueError("park only a dispatcher using at most 1 GiB")
    jobs[name] = dict(roots=jobs[name]["roots"], slots=slots, peak=peak)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("action", choices=["status", "adopt", "claim", "paused"])
    ap.add_argument("name", nargs="?")
    ap.add_argument("peak", type=int, nargs="?", help="joint peak of all children in GiB")
    ap.add_argument("slots", type=int, nargs="?", choices=range(SLOTS + 1))
    ap.add_argument("pid", nargs="*", type=int)
    a = ap.parse_args()
    if Path.cwd() != ROOT or not (PROCS / "meminfo").exists():
        ap.error("run in the bilayer project on Linux")
    TEMP.mkdir(parents=True, exist_ok=True)
    db = TEMP / "bilayer-reservations.json"
    epoch = (PROCS / "sys/kernel/random/boot_id").read_text().strip()
    with (TEMP / "bilayer-reservations.lock").open("a") as mutex:
        fcntl.flock(mutex, fcntl.LOCK_EX)
        store = json.loads(db.read_text()) if db.exists() else {}
        jobs = store["jobs"] if store.get("boot") == epoch else {}
        snap = snapshot()
        usage(jobs, snap, False)
        if a.action != "status":
            if not a.name or not a.pid or a.slots is None or not 0 < a.peak <= MAX_RESERVATION:
                ap.error("specify NAME PEAK SLOTS PID ...")
            if a.action != "adopt" and a.peak >= 16 and not a.slots:
                ap.error("large job needs a slot")
            if a.action == "paused":
                if len(a.pid) != 1:
                    ap.error("paused requires one Lake dispatcher")
                replace_paused(jobs, snap, a.name, a.pid[0], a.peak, a.slots)
            else:
                if a.name in jobs or any(pid not in snap[2] for pid in a.pid):
                    ap.error("duplicate name or process outside this checkout")
                jobs[a.name] = dict(peak=a.peak, slots=a.slots,
                                    roots=[[pid, snap[0][pid]] for pid in a.pid])
        u = usage(jobs, snap)
        if a.action in ("claim", "paused") and not allowed(u):
            print("deferred; no new reservation", file=sys.stderr)
            return 75
        stage = db.with_suffix(".part")
        stage.write_text(json.dumps(dict(boot=epoch, jobs=jobs)) + "\n")
        stage.replace(db)
        return 0


if __name__ == "__main__":
    raise SystemExit(main())
