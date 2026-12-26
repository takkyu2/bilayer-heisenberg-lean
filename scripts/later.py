"""Extra signed terms at degrees eight and nine, with the Wide7 centre.

Selection indices are positions in the full list *before* filtering by degree.
The optional ledger is a diagnostic. Neither its values nor the selection
heuristic are used to justify a price in the proof.
"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path

from scripts import slices
from scripts.compact import move, stamp, suggest, unique
from scripts.contour import triples
from scripts.overlap import grouped
from scripts.seventh import centre

NS = "Later9"
D = 239


def fix(s):
    return s.replace("scripts/slices.py", "scripts/later.py").replace(
        "import Bilayer.Slices.Later9", "import Bilayer.Below.Tables.Later9"
    ).replace("maxRecDepth 260000", "maxRecDepth 1000000").replace(
        "maxHeartbeats 320000000", "maxHeartbeats 0"
    )


def header(*deps):
    return fix(slices.shell(NS, deps))


def end():
    return slices.end(NS)


def distinguish(carry, panels):
    # Keep every carried word stationary. For distinct new words with equal
    # 32-bit sorting keys, use an extra translation, certified by route_eq.
    occupied = {stamp(w) for w, v in carry.items() if v}
    words = {suggest(w, 0)[0] for t in panels for T in t for w, _ in T if w and unique(w)}
    moved = {}
    for w in sorted(words):
        if carry.get(w, 0):
            continue
        z, n = w, 0
        while stamp(z) in occupied:
            n += 1
            z = move(w, (-n, 0))
        if n:
            moved[w] = (z, n)
        occupied.add(stamp(z))
    print("extra translations", len(moved))

    def route(w, s):
        assert s == 0
        z, code = suggest(w, s)
        if z in moved:
            z, n = moved[z]
            code -= 128 * n
            assert 0 <= code < 8192
        return z, code

    return route


def generate(selected, ledger):
    actions = []
    panels, _, _, _, _, mask, weight = slices.plan(
        centre(), (68, 100, 1, D), k=6, m=7, penultimate=3, extent=2,
        regroup=grouped, actions=actions,
    )
    panels.extend([[[]], [[]]])
    previous = 0
    bit = 1
    vote = 0
    prior_bit = 1
    if ledger:
        costs = [tuple(map(int, row.split())) for row in ledger.read_text().splitlines()]
        assert len(costs) == len(actions)
    assert selected and 0 <= min(selected) and max(selected) < len(actions)
    for i, (d, size, _, rows) in enumerate(actions):
        early = d < 6 or d == 6 and size <= 3 or d == 7 and size <= 2
        if early:
            previous += prior_bit
        if d <= 7:
            prior_bit *= 2
        if i in selected:
            assert 8 <= d <= 9 and size <= 2 and rows, i
            panels[d].append([(w, 24 * v) for w, v in rows])
        if early or i in selected:
            vote += bit
        if d <= 9:
            bit *= 2
    assert mask == previous
    print("selection", len(selected), "from", len(actions), "bits", vote.bit_length())
    if ledger:
        assert all(d == row[0] for (d, *_), row in zip(actions, costs))
        def keep(d, s):
            return d < 6 or d == 6 and s <= 3 or d == 7 and s <= 2
        tail = sum(costs[i][1] for i, (d, s, _, _) in enumerate(actions) if not keep(d, s))
        saved = sum(costs[i][1] for i in selected)
        print("tail", tail, "deduction", saved, "remaining", tail - saved)
    M = Counter()
    fees = []
    route = suggest
    for j, t in enumerate(panels):
        if j == 8:
            route = distinguish(M, panels[8:])
        M = Counter({k: D * v for k, v in M.items()})
        M.update(slices.finalRows(t, 0, route)[0])
        if j == 6:
            long_fee = weight(6, triples(M.items()))
            M = Counter({k: v for k, v in M.items() if v and len(k) <= 2})
        fee = weight(j, grouped([(k, v) for k, v in M.items() if v]))
        print("degree", j, "rows", sum(map(len, t)), "signed", len(M), "charge", fee)
        if j >= 7:
            fees.append(fee)
    print("long", long_fee, "bill", long_fee + max(fees))
    base = header().replace("@[expose]", "public import Bilayer.Seventh.Tables.Wide7Base\n\n@[expose]")
    yield NS + "Base", base + f"""abbrev stock := Wide7.stock
abbrev chart := Wide7.chart
abbrev whole := Wide7.whole
def mask : ℕ := {vote}
def result := retain 9 mask whole
""" + end()

    for name, text in slices.parts(NS, 0, panels, start=8, route=route):
        text = fix(text)
        if name in {NS + "Group8", NS + "Group9"}:
            j = name[-1]
            begin = text.index("def data" + j)
            end_defs = text.index("theorem verified" + j)
            module = NS + "Data" + j
            yield module, header(NS + "Base") + text[begin:end_defs] + end()
            text = (text[:begin] + text[end_defs:]).replace(
                "@[expose]",
                "public import Bilayer.Below.Tables." + module + "\n\n@[expose]",
            )
        yield name, text


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path("Bilayer/Below/Tables"))
    parser.add_argument("--selection", type=Path, default=Path("inputs/Later9.txt"))
    parser.add_argument("--ledger", type=Path)
    parser.add_argument("--write", action="store_true")
    opt = parser.parse_args()
    if opt.write:
        opt.out.mkdir(exist_ok=True, parents=True)
    selected = set(map(int, opt.selection.read_text().split()))
    count = 0
    for name, text in generate(selected, opt.ledger):
        path = opt.out / (name + ".lean")
        if opt.write:
            path.write_text(text)
        elif path.read_text() != text:
            raise ValueError(f"mismatch in {path}")
        count += 1
    print("written" if opt.write else "matched", count, "files")


if __name__ == "__main__":
    main()
