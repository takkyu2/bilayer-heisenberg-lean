"""Read the compacted arm sums and propose Lean lists, without trusting them.

The integer checks in the generated Lean files use Six.together and a
kernel reduction. At a displacement (x,y) the last coordinate of Addr is
the checkerboard bit. The physical layer is the same at both endpoints.
"""
import argparse
from pathlib import Path

DEFAULT = Path("docs/six-orbits.txt")


def tables(path=DEFAULT):
    rows = iter(path.read_text().splitlines())
    for line in rows:
        if not line.startswith("entry "):
            continue
        x, y, before, count = map(int, line.split()[1:])
        data = [tuple(map(int, next(rows).split())) for _ in range(count)]
        assert 0 <= y <= x and x+y <= 5
        assert all(k >= 0 and 0 <= j <= 5 - x - y and a for k, j, a in data)
        assert len({(k, j) for k, j, _ in data}) == count <= before
        yield (x, y), data


def front(x, y, data):
    name = str(x) + str(y)
    bit = "true" if (x+y) % 2 else "false"
    cells = ",\n    ".join(f"({a},{b},{c})" for a, b, c in data)
    return f"""module

public import Bilayer.Six.Portions

@[expose] public section
noncomputable section

namespace Bilayer.Dynamic.Six
open Translation Response Bilayer.Order
open Fourth

/-! Produced by scripts/six_front.py. The equality of integer rows
is verified in this module. -/

def end{name} : Addr := (({x},{y}),{bit})

def rows{name} : Lin := [
    {cells}]

set_option maxRecDepth 550000 in
set_option maxHeartbeats 0 in
theorem check{name} :
    Identifies (leftArms end{name}) (rightArms end{name}) rows{name} :=
  Identifies.direct (eq_of_beq (by decide +kernel))

theorem val{name} {{n : ℕ}} {{g : ℝ}} {{u : Wave (box n g)}}
    (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u) :
    val u rows{name} = 6912 * around u 5 end{name} :=
  check{name}.five hn hg hu (by norm_num [Close,end{name},Pauli.Patch.Inside])

end Bilayer.Dynamic.Six
"""


def partitions(path):
    """Read a post-order list from scripts/ArmTiles.lean."""
    iterator = iter(path.read_text().splitlines())
    for line in iterator:
        if not line.startswith("begin "):
            raise ValueError(line)
        x, y, nr, ns, limit = map(int, line.split()[1:])
        nodes = {}
        for packet in iterator:
            if packet == "done":
                break
            tag, key, length, count = packet.split()
            assert key not in nodes
            row = [tuple(map(int, next(iterator).split())) for _ in range(int(count))]
            assert row == sorted(row)
            nodes[key] = (tag, int(length), row)
        yield (x, y), (nr, ns, limit, nodes)


def partitioned(x, y, data, specification):
    nr, ns, limit, nodes = specification
    t = str(x) + str(y)
    s = front(x, y, data)
    preamble = s[:s.index("def rows")]
    after = s[s.index("theorem val"):]
    assert nodes["S"][2] == data
    processed = set()

    def entries(key, a, b, n, m):
        assert key not in processed
        processed.add(key)
        tag, k, row = nodes[key]
        suffix = t + key[1:]
        if tag == "leaf":
            assert k <= limit or n == m == 1
            proof = "Identifies.direct"
        else:
            assert tag in ("left", "right")
            left = tag == "left"
            assert 0 < k < (n if left else m)
            for l, op in (("L", "take"), ("R", "drop")):
                c = k if l == "L" else (n if left else m) - k
                yield from entries(key+l,
                    f"({a}.{op} {k})" if left else a,
                    b if left else f"({b}.{op} {k})",
                    c if left else n, m if left else c)
            proof = (f"Identifies.{tag} (A:={a}) (B:={b}) {k} "
                     f"check{suffix}L check{suffix}R")
        cells = ",\n    ".join(f"({i},{j},{d})" for i,j,d in row)
        yield f"""def rows{suffix} : Lin := [
    {cells}]

theorem check{suffix} :
    Identifies {a} {b} rows{suffix} :=
  {proof} (eq_of_beq (by decide +kernel))

"""
    body = "".join(entries("S", f"(leftArms end{t})", f"(rightArms end{t})", nr, ns))
    assert processed == set(nodes)
    return (preamble + f"-- ArmTiles limit {limit}\n"
            "set_option maxRecDepth 550000\nset_option maxHeartbeats 0\n"
            "set_option Elab.async false\n\n" + body + after)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", default=DEFAULT, type=Path)
    parser.add_argument("--tiles", type=Path)
    parser.add_argument("--out", type=Path, default=Path("Bilayer/Six"))
    parser.add_argument("--write", action="store_true")
    parser.add_argument("entries", nargs="+", type=int)
    args = parser.parse_args()
    table = dict(tables(args.input))
    tiles = dict(partitions(args.tiles)) if args.tiles else {}
    if args.write:
        args.out.mkdir(parents=True, exist_ok=True)
    for key in args.entries:
        x, y = divmod(key, 10)
        s = (partitioned(x, y, table[x, y], tiles[x, y]) if args.tiles
             else front(x, y, table[x, y]))
        path = args.out / f"Front{x}{y}.lean"
        if args.write:
            path.write_text(s)
        elif path.read_text() != s:
            raise ValueError(path)
        print("wrote" if args.write else "matched", path, len(table[x, y]))


if __name__ == "__main__":
    main()
