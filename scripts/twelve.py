"""Integer image tables for magnetization zero on twelve spins."""

import argparse
from functools import lru_cache
from itertools import combinations
from pathlib import Path

import numpy as np

from scripts.operators import act, canon_word
from scripts.patches import griddef, paint
from scripts.twelve_routes import (
    BITS,
    chi,
    colors,
    footer,
    header,
    permute,
    route,
)


def sites(full):
    if full:
        return tuple((i // 4 - 1, i // 2 % 2, i % 2) for i in range(12))
    return tuple((i // 4 - 1, i % 4 - 1, 0) for i in range(12))


def representatives(full):
    def orbit(w):
        return min(
            canon_word(tuple(permute(i, g) for i in w))
            for g in colors(full)
            if not g & 4
        )

    W = {(0, 0, 0, 0)}
    W.update(orbit((i, j, 0, 0)) for i, j in combinations(range(12), 2))
    for i, j, k, l in combinations(range(12), 4):
        W.update(orbit(w) for w in [(i, j, k, l), (i, k, j, l), (i, l, j, k)])
    return sorted(W)


@lru_cache(None)
def assignment(full, d):
    paths, reps = route(full, d)
    size = len(reps)
    i = np.zeros(4096, dtype=int)
    v = np.zeros(4096, dtype=int)
    for x, (j, g) in paths.items():
        if j < size:
            i[x] = j
            v[x] = chi(d, g)
    return i, v, size


@lru_cache(None)
def moved(w):
    return np.array([act(w, i) for i in BITS])


def atom(full, d, w):
    i, v, r = assignment(full, d)
    x, y = np.asarray(BITS), moved(w)
    out = np.bincount(r * i[x] + i[y], weights=v[x] * v[y], minlength=r * r)
    return out.astype(np.int64).reshape(r, r)


def encode(M):
    assert M.min() >= -32 and M.max() < 32
    z = (M.ravel() + 32).astype(np.uint8)
    # Four little-endian six-bit integers in three bytes.
    a, b, c, d = np.pad(z, (0, -len(z) % 4)).reshape(-1, 4).T
    out = np.stack((a | b << 6, b >> 2 | c << 4, c >> 4 | d << 2), axis=1)
    return int.from_bytes(out.tobytes(), "little")


def tag(full):
    return "Slab" if full else "Flat"


def column(full, w):
    return {k: t * (2 if full else 1) for k, t in paint(sites(full), w).items()}


def split(rows, k):
    return [rows[j : j + k] for j in range(0, len(rows), k)]


def total(batches, word):
    names = [f"{word}{j}" for j in range(len(batches))]
    if len(names) < 70:
        return " ++ ".join(names)
    return tree(names, lambda l, r: f"({l} ++ {r})")


def tree(names, op):
    n = len(names)
    if n == 1:
        return names[0]
    return op(tree(names[: n // 2], op), tree(names[n // 2 :], op))


def masks(full, batches):
    buf = header(full, ["Parts", tag(full) + "Routes"])
    for j, rows in enumerate(batches):
        buf += f"def group{j} : List Mask4 :=\n  {rows}\n\n"
    buf += f"def masks :=\n  {total(batches,'group')}\n"
    return buf + footer(full)


def images(full, batches, d):
    buf = header(full, [tag(full) + "Masks"])
    proof = ""
    for j, rows in enumerate(batches):
        vec = ",\n   ".join(hex(encode(atom(full, d, w))) for w in rows)
        buf += f"""def matrix{d}_{j} : List ℕ :=
  [{vec}]

theorem action{d}_{j} : verifyImages map{d} group{j} matrix{d}_{j} := by
  decide +kernel

"""
        if j:
            proof = f"verify_append ({proof})\n    action{d}_{j}"
        else:
            proof = f"action{d}_{j}"
    if len(batches) >= 70:
        proof = tree(
            [f"action{d}_{j}" for j in range(len(batches))],
            lambda l, r: f"(verify_append {l}\n    {r})",
        )
    buf += f"""def full{d} :=
  {total(batches,f"matrix{d}_")}

theorem checked{d} : verifyImages map{d} masks full{d} :=
  {proof}
"""
    return buf + footer(full)


def deck(full, batches):
    buf = header(full, [tag(full) + "Masks"])
    buf += """open Classical Finset Filter Topology
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel

"""
    buf += griddef(sites(full), "boxMap")
    flag = str(full).lower()

    def literal(t):
        return "[" + ",".join(f"({i},0,{x})" for i, x in sorted(t.items())) + "]"

    for j, rows in enumerate(batches):
        vals = ",\n   ".join(literal(column(full, w)) for w in rows)
        buf += f"""def rows{j} : List Lin :=
  [{vals}]

theorem row{j} : columns {flag} boxMap group{j} = rows{j} := by
  exact eq_of_beq (by decide +kernel)

"""
    theorems = ",".join(f"row{j}" for j in range(len(batches)))
    buf += f"""def deck := {total(batches,"rows")}

theorem deck_eq : columns {flag} boxMap masks = deck := by
  simp only [masks,columns_append,{theorems},deck]
"""
    return buf + footer(full)


def block(full):
    name = tag(full)
    ds = colors(full)
    flag = str(full).lower()
    files = [f"{name}Image{d}" for d in ds] + [f"{name}Deck"]
    buf = header(full, files)
    buf += """open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel

def Ready (c : List ℤ) (f : ℕ → Factor) : Prop :=
"""
    buf += " ∧\n".join(
        f"  test map{d}.size (Route.cost (mix masks c)) (weightedImage map{d}.size full{d} c) (f {d})"
        for d in ds
    )
    hyps = ",".join(f"h{d}" for d in ds)
    buf += f"""

theorem colors {{c : List ℤ}} {{f : ℕ → Factor}} (h : Ready c f) :
    AllColors {flag} (mix masks c) := by
  rcases h with ⟨{hyps}⟩
  rintro (_|_) (_|_) (_|_) <;> simp only [Bool.false_eq_true,↓reduceIte]
"""
    digits = 4 if full else 3
    if full:
        buf += "  all_goals rintro (_|_)\n"
    for x in ds:
        d = int(format(x, f"0{digits}b")[::-1], 2)
        buf += f"  · exact certified ready{d} checked{d} h{d}\n"
    buf += """
theorem positive {c : List ℤ} {f : ℕ → Factor} (h : Ready c f)
    {n : ℕ} {g : ℝ} {u : Wave (box n g)} (hn : 12 < side n) (hu : mass u = 1) :
    0 ≤ Lin.val u (linear deck c) :=
  linear_nonneg deck_eq (colors h) hn hu
"""
    return buf + footer(full)


def sources(full, W):
    prefix = tag(full)
    batches = split(W, 5 if full else 3)
    yield prefix + "Masks", masks(full, batches)
    yield prefix + "Deck", deck(full, batches)
    for d in colors(full):
        yield prefix + f"Image{d}", images(full, batches, d)
    yield prefix + "Block", block(full)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("kind", choices=("slab", "flat"))
    cli.add_argument("--write", action="store_true")
    cli.add_argument("--out", type=Path, default=Path("Bilayer/Twelve"))
    args = cli.parse_args()
    full = args.kind == "slab"
    W = representatives(full)
    if args.write:
        args.out.mkdir(parents=True, exist_ok=True)
    for name, text in sources(full, W):
        src = args.out / (name + ".lean")
        if args.write:
            src.write_text(text)
        if src.read_text() != text:
            raise ValueError(src)
        print("matched", src, len(text))


if __name__ == "__main__":
    main()
