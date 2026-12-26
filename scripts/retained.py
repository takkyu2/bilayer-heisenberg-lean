"""Cross-check indices and filtered centre rows of the degree-eight/nine proof.

The Lean interpreter supplies names for the factors. The kernel checks the
two list equalities in Origins and all three prefiltered coefficients.
"""
import argparse
from pathlib import Path
import re


def source(j):
    if j == 6:
        return Path("Bilayer/Seventh/Tables/Wide7Base.lean")
    return Path("Bilayer/Slices/Wide6Base.lean")


def check(report, root):
    selected = list(map(int, Path("inputs/Later9.txt").read_text().split()))
    header, *data = report.read_text().splitlines()
    assert header == "actions 23336"
    idx = []
    action = {8: [], 9: []}
    for row in data:
        i, j, k, n, count, largest, factors = row.split(maxsplit=6)
        idx.append(int(i))
        arm = action[int(j)]
        assert int(k) == len(arm) + 1 and 0 <= int(count) <= int(n)
        assert 0 <= int(largest) < 2**63
        arm.append("  line " + factors)
    assert idx == sorted(selected) and len(set(idx)) == len(idx)
    origins = (root / "Origins.lean").read_text()
    for j, entries in action.items():
        expected = f"def explicit{j} : List Rows := [[],\n" + ",\n".join(entries) + "]\n"
        assert expected in origins
        print("matched", len(entries), "products at degree", j)
    for j, count in ((6, 641), (5, 329), (4, 143)):
        pattern = rf"\| {j} => \(bundle 0 \[([^\]]+)\]"
        literal = re.search(pattern, source(j).read_text()).group(1)
        full = list(map(int, re.findall(r"\d+", literal)))
        numbers = [x for x in full if ((x >> 64) & 15) <= 1]
        assert len(numbers) == count
        theorem = "ShortRows.lean" if j == 6 else "CacheSmall.lean"
        target = (root / theorem).read_text()
        pattern = rf"def short{j} : Rows := \(bundle 0 \[([^\]]+)\]"
        actual = list(map(int, re.findall(r"\d+", re.search(pattern, target).group(1))))
        assert actual == numbers
        print("matched", count, "of", len(full), "rows at degree", j)


def cached(text):
    """Rewrite only leaf proofs requiring a large prefiltered expression."""
    names = {
        "8ABABB": 31, "8ABBA": 32, "8ABBBA": 33,
        "8BABBB": 46, "8BBAA": 47, "8BBABA": 48, "8BBBBABBBA": 61,
    }

    def rewrite(m):
        name = m.group(2)
        for root, number in names.items():
            if name.startswith(root):
                spine = ["seg"+name[:j] for j in range(len(name), len(root), -1)]
                unfold = "  unfold " + " ".join(spine) + "\n" if spine else ""
                return m.group(1) + unfold + f"  rw [Origins.saved{number}]\n  decide +kernel"
        return m.group(0)

    new = re.sub(r"(theorem verified(8[AB]+) : eqRows [^\n]*\n)  decide \+kernel", rewrite, text)
    if new != text:
        new = new.replace("@[expose]", "public import Bilayer.Below.CacheSmall\n\n@[expose]")
    return new


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("--root", type=Path, default=Path("Bilayer/Below"))
    args = parser.parse_args()
    check(args.report, args.root)


if __name__ == "__main__":
    main()
