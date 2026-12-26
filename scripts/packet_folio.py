"""Generate optional intermediate witnesses for the two degree-five column checks.

The input remains the original 27,540 rows in each direction. The Lean
kernel checks their ordered grouping, the integer prices and the
selected sites of every group, then all six savings and the proposed test.
"""

import argparse
import itertools
import math
import re
from pathlib import Path

NAMES = {242: "Contour", 241: "Paired", 240: "LevelFive", 239: "Below"}


def pairing(code):
    return [
        (code >> (68 + 24 * k) & 4095, code >> (80 + 24 * k) & 4095)
        for k in range(code >> 64 & 15)
    ]


def coefficient(code):
    return (1 - 2 * (code % 2)) * ((code >> 1) & ((1 << 63) - 1))


def arrange(seq, depth):
    if not seq or not depth:
        return seq
    head = seq[0]
    left = [a for a in seq[1:] if a[0] <= head[0]]
    right = [a for a in seq[1:] if a[0] > head[0]]
    return arrange(left, depth - 1) + [head] + arrange(right, depth - 1)


def indexed(code):
    legs = pairing(code)
    ends = sorted(itertools.chain.from_iterable(legs))
    assert len(ends) <= 18
    key = 1
    for a in ends:
        key = key * 4096 + a
    return ((key * 2654435761) % 4294967291, ends, code, coefficient(code), legs)


def pick(k, legs):
    for i, (x, y) in enumerate(legs):
        if k in (x, y):
            legs.pop(i)
            return x + y - k
    return k


def cycles(a, b):
    rest = list(b)
    res = 1
    for x, y in a:
        u = pick(x, rest)
        if y == u:
            res *= 3
        else:
            w = pick(y, rest)
            rest.insert(0, (u, w))
    return res


def cost(den, L, K, group):
    d = len(group[0][-1])
    gram = 0
    for i, (_, _, _, c, p) in enumerate(group):
        gram += c * c * 3 ** len(p)
        gram += 2 * c * sum(w * cycles(p, q) for _, _, _, w, q in group[i + 1 :])
    root = math.isqrt(abs(gram) // (3**d)) + 1
    fee = root * 68**d * 10**12 // (den**5 * 100**d) + 1
    ends = group[0][1]
    chosen = [x for x in L if x in ends] or [x for x in K if x in ends]
    return fee, chosen


def write(path, imports, namespace, body, flag):
    lines = [
        "module",
        "",
        *(f"public import {k}" for k in imports),
        "",
        "@[expose] public section",
        "noncomputable section",
        "",
        f"namespace {namespace}",
        "open Diagram Diagram.Compact Diagram.Weighted Packets.Folio",
        "open Long (lo hi)",
        "",
        "set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 0",
        "set_option Elab.async false",
        "",
        body,
        "",
        f"end {namespace}",
        "",
    ]
    text = "\n".join(lines)
    if flag:
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_text(text)
    if path.read_text() != text:
        raise ValueError("Mismatched " + str(path))


def generate(den, branch, source, target, flag):
    name = NAMES[den]
    loc = f"Bilayer.{name}.{branch}"
    space = f"Bilayer.Triplet.Cluster.Stamp.{name}.{branch}"
    root = target / name / branch / "Proofs"
    first = branch == "Forward"
    marks = ([2017, 2082, 2080], [2209, 2146, 2144])
    L, K = marks if first else marks[::-1]
    sides = "lo hi" if first else "hi lo"
    path = source / name / branch / "Rows.lean"
    codes = [int(a) for a in re.findall(r"\b\d{15,}\b", path.read_text())]
    if len(codes) != 27540:
        raise ValueError("Unexpected row count")
    tagged = arrange(list(map(indexed, codes)), 72)
    groups = [list(g) for _, g in itertools.groupby(tagged, lambda e: e[1])]
    bills = [cost(den, L, K, g) for g in groups]
    totals = [sum(a for a, _ in bills)]
    totals += [sum(a // len(m) for a, m in bills if k in m) for k in L + K]
    print(name, branch, len(codes), len(groups), totals, flush=True)

    def emit(key, imports, body):
        write(root / (key + ".lean"), imports, space + ".Proofs", body, flag)

    data = []
    proofs = []
    blocks = []
    prices = []
    parts = []
    unit = "(reduced measure) 5 " + sides
    for i, start in enumerate(range(0, len(groups), 150)):
        stop = start + 150
        ix = f"{i:02d}"
        block, book, part = "group" + ix, "bill" + ix, "checked" + ix
        rows = ",\n  ".join(str([r[2] for r in g]) for g in groups[start:stop])
        rates = ",\n  ".join(f"({f},{m})" for f, m in bills[start:stop])
        emit(
            "Data" + ix,
            ["Bilayer.Contour.Column.Folio", f"Bilayer.{name}.Column.Init"],
            f"def {block} : List Rows := blocks [\n  {rows}]\n\n"
            f"def {book} : List Bill := [\n  {rates}]",
        )
        data.append(loc + ".Proofs.Data" + ix)
        emit(
            "Check" + ix,
            [data[-1]],
            f"theorem {part} : {block}.map (Packets.Folio.charge {unit}) = {book} := by\n"
            f"  apply Packets.Folio.matched\n  decide +kernel",
        )
        proofs.append(loc + ".Proofs.Check" + ix)
        blocks.append(block)
        prices.append(book)
        parts.append(part)

    def join(words, op):
        xs = list(words)
        while len(xs) > 1:
            xs = [
                op(xs[i], xs[i + 1]) if i + 1 < len(xs) else xs[i]
                for i in range(0, len(xs), 2)
            ]
        return xs[0]

    plus = lambda a, b: f"({a} ++ {b})"
    combine = lambda a, b: f"(Packets.Folio.append {a} {b})"
    emit(
        "AllData",
        data,
        f"def batches : List Rows :=\n  {join(blocks,plus)}\n\n"
        f"def prices : List Bill :=\n  {join(prices,plus)}",
    )
    if den == 242:
        emit(
            "Wiring",
            [loc + ".Rows", loc + ".Proofs.AllData"],
            "theorem routed : Packets.Folio.same (Loops.groups (Loops.sortedRows rows)) batches = true := by\n"
            "  decide +kernel",
        )
    else:
        from scripts import packet_routes

        packet_routes.generate(source, branch, codes, pairing, coefficient, loc, emit, blocks, join)
    emit(
        "Balance",
        [loc + ".Proofs.AllData"],
        f"theorem settled : Packets.Folio.passes {sides} prices coupon = true := by\n  decide +kernel",
    )
    emit(
        "Combined",
        proofs + [loc + ".Proofs.AllData"],
        f"theorem charged : batches.map (Packets.Folio.charge {unit}) = prices :=\n  {join(parts,combine)}",
    )
    write(
        root.parent / "Checked.lean",
        [loc + ".Proofs." + f for f in ("Wiring", "Balance", "Combined")],
        space,
        f"theorem score : Packets.checkTerms {unit}\n"
        "    (Loops.groups (Loops.sortedRows rows)) coupon = true :=\n"
        "  Packets.Folio.certified Proofs.routed Proofs.charged Proofs.settled",
        flag,
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--denominator", type=int, choices=NAMES, required=True)
    p.add_argument(
        "--direction", choices=("Forward", "Reverse", "both"), default="both"
    )
    p.add_argument("--source", type=Path, default=Path("Bilayer"))
    p.add_argument("--out", type=Path, default=Path("Bilayer"))
    p.add_argument("--write", action="store_true")
    a = p.parse_args()
    for branch in ("Forward", "Reverse") if a.direction == "both" else [a.direction]:
        generate(a.denominator, branch, a.source, a.out, a.write)


if __name__ == "__main__":
    main()
