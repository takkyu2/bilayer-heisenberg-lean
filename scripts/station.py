"""Price both modes with the conserved current row. The Lean nodes include all data."""

from collections import defaultdict
from pathlib import Path

import numpy as np
from scripts import quintic as qt
from scripts.dual import R, propose, frequencies, price_lp, knot, factor
from scripts.wide import plane10, words

qt.patches["plane"] = tuple(plane10)
constraint = [
    [3, 0, -2],
    [25, 0, 2],
    [25, 1, -2],
    [27, 1, 2],
    [604, 0, 1],
    [1378, 0, -1],
    [42068, 0, 2],
    [42078, 1, -1],
    [42086, 0, -2],
    [42134, 0, -1],
    [51204, 0, -1],
    [51846, 0, 1],
    [53796, 0, -2],
    [54454, 0, 2],
    [57818, 0, -2],
    [57826, 0, -1],
    [57826, 1, 1],
    [57834, 0, 2],
    [57882, 0, 1],
    [65526, 0, 1],
]


def augmented(g, p, ids, ix, U, pk, s, z, W):
    for i, d, q in constraint:
        ix(i)
    a = np.zeros(p.m)
    for i, d, q in constraint:
        a[ix(i)] += g**d * q
    p.add(a, "eq", "row")
    qt.extra(g, p, ids, ix, U, pk, s, z, W)


def model(j, trial, n=14):
    g = j / 1000
    e, t = trial(j)
    p = propose(
        g,
        n=n,
        binding=(e + g * t) / 1e8,
        extra=augmented,
        F=frequencies((2, 1), (4, 4), (3, 2)),
        words=words,
        patch="arm plane" if j < 1000 else "arm star",
    )
    p.polys[4] = np.array([[p.y["m4"][0]], [0.0]])
    p.adjust = -p.y["row"][0]
    return p


def target(p):
    local = qt.local(p, words=words)
    for i, d, q in constraint:
        local[i] += p.adjust * p.g**d * q
    print(
        "adjust",
        round(p.adjust, 9),
        "maxres",
        max(abs(v) for i, v in local.items() if i not in (0, 3, 27)),
        flush=True,
    )
    return -12 * local[27], -12 * local[3] / p.g, local[0] + p.H * p.E


def certificate(t, slack):
    a = round(t.p.adjust * R)

    def signal(q):
        x = qt.signal(q)
        for i, d, v in constraint:
            x[i, d] += v * a
        return x

    A = knot(t, slack=slack, signal=signal, patch=lambda x: qt.local_sum(x, words))
    A.adjust = a
    return A


from scripts import range as rg
import argparse

inputs = {
    98: [1126, 83, 564, 64, 33, 21, 180, 82],
    1677: [752, 1682, 449, 632, 233, 135, 84, 34],
}
prices = {98: (66209482, 8343478), 1677: (55668016, 20887723)}


def trial(j):
    return prices[98 if j < 1000 else 1677]


def energy():
    old = rg.trials
    rg.trials = inputs
    try:
        yield "Vectors", rg.vectors()
        for i, z in inputs.items():
            coeff = []
            for b, name in enumerate(rg.names):
                s, v = rg.bound(i, bool(b), z)
                coeff.append(v)
                yield name + str(i), s.replace(
                    "Bilayer.Range.Vectors", "Bilayer.Station.Vectors"
                )
            assert tuple(coeff) == prices[i]
            out = rg.header(f"Layers{i}\npublic import Bilayer.Range.Vertical{i}")
            out += f"""theorem proven{i} : Proven z{i} {coeff[0]} {coeff[1]} :=
  ⟨rfl,Layers{i}.bound,Vertical{i}.bound⟩
"""
            yield "Energy" + str(i), out.replace(
                "import Bilayer.Range.", "import Bilayer.Station."
            ) + rg.footer
    finally:
        rg.trials = old


def find(j, d=24):
    p = model(j, trial)
    for size in [481, 541, 721, 801]:
        t = price_lp(p, n=d, points=size, build=qt.blocklp, goal=target)
        if t is not None:
            break
    if t is None:
        raise ValueError("no LP solution")
    for slack in [2e-6, 5e-6, 1e-5, 2e-5, 4e-5]:
        try:
            A = certificate(t, slack)
            U, D = qt.confirm(A.q, True), qt.confirm(A.q, False)
            for C in A.data.values():
                for i in range(8):
                    factor(C, i, words=words)
            print(
                "candidate",
                j,
                slack,
                [(w, len(s)) for w, s in U + D],
                "floor",
                round(qt.cover(A, A, trial=trial(j), degree=4, verbose=False), 9),
                flush=True,
            )
            return A
        except ArithmeticError as err:
            print("retry", j, slack, err, flush=True)
    raise ValueError(j)


def generate(A):
    return (
        qt.generate(A, words, wide=True)
        .replace(
            "public import Bilayer.Quintic.Knot",
            "public import Bilayer.Station.Criterion",
        )
        .replace("Bilayer.Wide.W", "Bilayer.Station.W")
        .replace("Block Signal Quintic", "Block Signal Quintic Wide")
        .replace("scripts/extended.py", "scripts/station.py")
        .replace("bill Q E = kinetic", f"account Q E ({A.adjust}) = kinetic")
        .replace("exact certify", "exact accepted")
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("nodes", type=int, nargs="*")
    parser.add_argument("--energy", action="store_true")
    parser.add_argument("--out", type=Path, default=Path("Bilayer/Station"))
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.write:
        args.out.mkdir(parents=True, exist_ok=True)

    def emit(name, s):
        path = args.out / (name + ".lean")
        if args.write:
            path.write_text(s)
        if path.read_text() != s:
            raise ValueError(path)
        print("matched", path, flush=True)

    if args.energy:
        for name, s in energy():
            emit(name, s.replace("scripts/range.py", "scripts/station.py"))
    prev = None
    for j in args.nodes:
        a = find(j)
        if prev and prev.ref < j and trial(prev.ref) == trial(j):
            print(
                "interval",
                prev.ref,
                j,
                qt.cover(prev, a, trial=trial(j), degree=4, verbose=False),
                flush=True,
            )
        emit("W" + str(j), generate(a))
        prev = a


if __name__ == "__main__":
    main()
