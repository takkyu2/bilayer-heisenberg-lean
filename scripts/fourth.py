"""Propose the integer row for the zero-displacement fourth moment.

The Lean checker independently expands the commutator and all coincidences.
"""
from pathlib import Path
from scripts.moments import scalar_mom, literal


def fourth():
    samples = [scalar_mom(g, (0, 0, 0), 4) for g in (0, 1, -1, 2, -2)]
    out = []
    for i in sorted(set().union(*samples)):
        p, a, b, c, d = (96 * row[i] for row in samples)
        e = (a + b) / 2 - p
        f = (a - b) / 2
        x = ((c + d) / 2 - p - 4 * e) / 12
        y = ((c - d) / 4 - f) / 3
        for j, v in enumerate([p, f - y, e - x, y, x]):
            if v:
                assert int(v) == v
                out.append((i, j, int(v)))
    return out


if __name__ == "__main__":
    text = (Path(__file__).resolve().parents[1] / "Bilayer/Fourth/Row.lean").read_text()
    row = text.split("def fourthRow : Lin :=")[1].split("\n\n")[0].strip()
    if literal(fourth()) != row:
        raise SystemExit("Mismatch in fourthRow")
    print("matched fourthRow")
