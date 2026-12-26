"""Build the imported isotropic tables with standard Lake in memory-limited rounds.

This scheduling is optional. The final Lake invocation checks the roots again.
Weights (GiB) reflect the group memory measurements recorded for the
single-layer isotropic tables in takkyu2/square-xxz-lean.
"""

import argparse
import os
from pathlib import Path
import re
import subprocess

GROUPS = {"Atlas", "Tiled", "Measures", "SheetData"}
ROOTS = ["XXZ.Atlas.Credit", "XXZ.AtlasEnergy", "XXZ.BandsTransfer"]


def cost(path):
    stem = path.stem
    group = path.parent.name
    if group == "SheetData":
        if stem.startswith("PlanePayment"):
            return 54
        if stem.startswith("PlaneCentre"):
            return 24
        return 16
    if group == "Atlas":
        if "By" in stem and path.stat().st_size > 235000:
            return 26
        return 12
    if group == "Measures":
        return 20
    return 7


def plan(jobs, memory):
    files = {}
    deps = {}
    root = Path("Single")
    for path in sorted(root.rglob("*.lean")):
        key = ".".join(path.relative_to(root).with_suffix("").parts)
        files[key] = path
        imports = set()
        with path.open() as handle:
            for line in handle:
                m = re.match(r"(?:public )?import ((?:XY|XXZ)\.\S+)", line)
                if m:
                    imports.add(m[1])
                if line.startswith(("@[expose]", "namespace ", "noncomputable ", "open ")):
                    break
        deps[key] = imports
    pending = {k for k, path in files.items() if path.parent.name in GROUPS}
    if memory < max(cost(files[x]) for x in pending):
        raise ValueError("A single module needs a larger memory budget")

    # Include indirect table imports via regular modules.
    seen = {}

    def closest(key):
        if key in pending:
            return {key}
        if key not in seen:
            seen[key] = set().union(*(closest(x) for x in deps[key]))
        return seen[key]

    prerequisites = {k: set().union(*(closest(i) for i in deps[k])) for k in pending}
    baseline = [k for k in files if not closest(k)]
    top = set(baseline).difference(*[deps[k] for k in baseline])
    yield sorted(top)
    while pending:
        ready = [k for k in pending if not prerequisites[k] & pending]
        if not ready:
            raise RuntimeError("Cycle in table imports")
        ready.sort(key=lambda k: (-cost(files[k]), -files[k].stat().st_size, k))
        batch, available = [], memory
        for k in ready:
            if len(batch) >= jobs:
                break
            used = cost(files[k])
            if used <= available:
                batch.append(k)
                available -= used
        yield batch
        pending.difference_update(batch)
    yield ROOTS


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--jobs", type=int, default=8)
    arg.add_argument("--gib", type=int, default=78)
    arg.add_argument("--resume", type=int, default=1)
    arg.add_argument("--plan", action="store_true")
    args = arg.parse_args()
    if args.jobs < 1:
        arg.error("need a positive number of jobs")
    env = dict(os.environ, LEAN_NUM_THREADS=str(args.jobs))
    groups = list(plan(args.jobs, args.gib))
    for index, batch in enumerate(groups, start=1):
        if index < min(args.resume, len(groups)):
            continue
        print(f"Round {index}/{len(groups)}", *batch, flush=True)
        if not args.plan:
            subprocess.run(["lake", "build", *batch], check=True, env=env)


if __name__ == "__main__":
    main()
