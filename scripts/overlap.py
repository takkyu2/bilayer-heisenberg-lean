"""Generate the overlap prices. All rows, charges and comparisons are Lean-checked."""

import argparse
from math import isqrt
from pathlib import Path
from scripts.slices import proposal, plan, shell, end, finalRows


def grouped(rows):
    singles = []
    terms = {}
    for word, x in rows:
        if len(word) != 2:
            singles.append((word, x))
            continue
        (i, j), (k, l) = word
        if j <= k:
            key, t = (i, j, k, l), 0
        elif j <= l:
            key, t = (i, k, j, l), 1
        else:
            key, t = (i, k, l, j), 2
        terms.setdefault(key, [0, 0, 0])[t] += x
    for a, b, c in terms.values():
        q = (a + b + c) ** 2 + 2 * (a * a + b * b + c * c)
        singles.append((((0, 0), (0, 0)), isqrt(q // 3) + 1))
    return singles


def costs(r, scale):
    _, _, tail, _, _, mask, weight = plan(r, scale, exact=False, regroup=grouped)
    near, _, roots, _ = r
    X, Z = [V[len(near) :] for V in (roots[0], roots[2])]

    def budget(V):
        return sum(
            weight(j, grouped([e for i, T, _ in V if i == j for e in T]))
            for j in range(1, 7)
        )

    j, T, _ = X[0]
    A = max(budget(X), weight(j, T) + budget(X[1:]))
    return tail, A, budget(Z), mask, weight


def header(key, deps):
    text = shell(key, deps)
    return text.replace("scripts/slices.py", "scripts/overlap.py").replace(
        "open Function Translation Compact Weighted",
        "open Function Translation Compact Weighted Overlap",
    )


def prices(ns, s, r, settings=(("Start", 69, 1, 250), ("Fine", 69, 2, 501))):
    panels, _, _, _, _, bits, _ = plan(r, (69, 100, 1, 250))
    low = [grouped(finalRows(t, s)[0].items()) for t in panels]
    for label, P, N, D in settings:
        tail, A, B, mask, w = costs(r, (P, 100, N, D))
        assert bits == mask
        f = [w(j, T) for j, T in enumerate(low)]
        assert f[:4] == [0] * 4
        key = ns + "." + label
        x = ns + label + "Tail"
        out = header(key, [ns + "Base"]).replace(
            "@[expose]", "public import Bilayer.Overlap.Response\n\n@[expose]"
        )
        base = ns + label + "Unit"
        yield base, out + f"def units : Units := ⟨{P},100,{N},{D}⟩\n" + end(key)
        cost = header(key, [base]).replace("import Bilayer.Slices.", "import Bilayer.Overlap.")
        yield ns + label + "Sizes", cost + f"""theorem sizes : budget units 6 (xs added) ≤ {A} ∧ budget units 6 (ws added) ≤ {B} ∧
    sumPlan units (xs (added.take 1)) + budget units 6 (xs added.tail) ≤ {A} := by
  decide +kernel
""" + end(key)
        out = cost + f"""theorem rest : sumPlan units (reject 6 mask (response' 6 5 localData stock)) ≤ {tail} := by
  decide +kernel
"""
        yield x, out + end(key)
        out = header(key, [ns + "Sums", base]).replace(
            f"import Bilayer.Slices.{base}",
            f"import Bilayer.Overlap.{base}\npublic import Bilayer.Overlap.Error",
        )
        out += f"""def ceiling : ℕ → ℕ
  | 4 => {f[4]}
  | 5 => {f[5]}
  | 6 => {f[6]}
  | _ => 0

"""
        for j in range(7):
            out += f"theorem amount{j} : grouped units {j} data{j} ≤ ceiling {j} := by decide +kernel\n\n"
        out += "theorem steps (j : ℕ) (hj : j ≤ 6) : Priced chart units stock result j (ceiling j) := by\n  interval_cases j\n"
        for j in range(7):
            out += f"  · exact ⟨_,rep{j},amount{j}⟩\n"
        yield ns + label + "Price", out + end(key)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    folder = Path(__file__).resolve().parents[1] / "Bilayer" / "Overlap"
    for s in (0, 4):
        ns = "Small6" if s else "Wide6"
        for name, text in prices(ns, s, proposal(s)):
            path = folder / (name + ".lean")
            if args.write:
                path.write_text(text)
            if path.read_text() != text:
                raise SystemExit("Mismatch: " + str(path))
            print("matched", path.name)


if __name__ == "__main__":
    main()
