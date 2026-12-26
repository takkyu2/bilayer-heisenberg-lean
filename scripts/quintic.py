"""Look for radial prices including frequency moment four.

Run from the directory with lakefile.toml. Floating point is confined to
candidate selection. The field and all integer lists are checked by Lean.
"""

from scripts.dual import (
    R,
    NS,
    Poly,
    ls,
    price,
    bands,
    litLin,
    totals,
    patchblock,
    propose,
    price_lp,
    frequencies,
    eqP,
    patches,
    cover,
    knot,
    factor,
    np,
    sp,
)
from scripts.fourth import fourth
from scripts.additions import words
from scripts.moments import assemble, scalar_mom
from scripts.order import moments, pole0, pole1
from scripts.patches import paint
from numpy.polynomial.chebyshev import chebvander
from collections import defaultdict
from pathlib import Path
import argparse


def trial(j):
    return (66081235, 9237784) if j < 1000 else (56429911, 20424075)


def extra(g, p, ids, ix, U, pk, s, z, W):
    T = len(z)
    U[4] = p.var(T)
    A = sp.lil_matrix((6 * T, p.m))
    for h, k in enumerate((0, 1, 2, 2, 3, 4)):
        A[np.arange(h, 6 * T, 6), U[k]] = np.sqrt(2) if h in (1, 3, 4) else 1
    p.add(A, "p3")
    co = defaultdict(float)
    for a, t in scalar_mom(g, (0, 0, 0), 4).items():
        co[ix(a)] += float(t)
    v = np.zeros(p.m)
    v[U[4]] = -W
    for i, t in co.items():
        v[i] = t
    p.add(v, "eq", "m4")
    for a, j in ids.items():
        if a == 0:
            continue
        C = sp.lil_matrix((2, p.m))
        C[:, 0] = 9
        C[0, j] = 1
        C[1, j] = -1
        p.add(C, "ge")


def priced(j, n=14, words=words, patch="arm star", trial=trial):
    g = j / 1000
    e, t = trial(j)
    p = propose(
        g,
        n=n,
        binding=(e + g * t) / 1e8,
        extra=extra,
        F=frequencies((2, 1), (3, 2), (3, 2)),
        words=words,
        patch=patch,
    )
    p.polys[4] = np.array([[p.y["m4"][0]], [0.0]])
    return p


def local(p, polys=None, q=None, H=None, words=words):
    if polys is None:
        polys = p.polys
    if q is None:
        q = p.q
    if H is None:
        H = p.H
    res = defaultdict(float)
    for k, m, l in p.F:
        for a, e, x in assemble(k, m, l):
            res[a] += (1 if k != 3 else -1) * polys[k][l, m] / (96 * 4**m) * p.g**e * x
    for a, e, x in fourth():
        res[a] -= polys[4][0, 0] / 96 * p.g**e * x
    for P in p.patches:
        for w, y in zip(words, q[P]):
            for a, x in eqP(patches[P], w).items():
                res[a] -= y * x
    res[27] += H / 2
    res[3] += H * p.g / 8
    return res


def targets(p, words=words):
    res = local(p, words=words)
    return -12 * res[27], -12 * res[3] / p.g, res[0] + p.H * p.E


def blocklp(p, s, n, lo, points, polys, extra=False, flex=False, half=None):
    M, Z = moments(n)
    z = np.cos(np.linspace(0, np.pi, points))
    if half is not None:
        z = np.r_[z[z > 0] if half else z[z < 0], 0.0]
    if s == 1:
        z = np.r_[z, 1 - ((65537 if half else 92682) / 65536) ** 2]
        dlt = np.sqrt(1 - z)
        B = np.c_[chebvander(z, n) * dlt[:, None], np.ones(len(z))]
        m = np.r_[M, pole0]
        mx = np.r_[M + Z, pole0 + pole1]
        k = 8.0
    else:
        z = np.r_[z, (0 if half is False else 1) + 1 / 65536]
        dlt = np.ones_like(z)
        B = chebvander(z, n)
        m = M
        mx = M + Z
        k = 8 - 8 * z + 4 * lo
    k = np.broadcast_to(k, len(z))
    w, v, b = [
        np.polynomial.polynomial.polyval(z, polys[h][0] + s * polys[h][1])
        for h in (0, 2, 3)
    ]

    c = polys[4][0, 0]
    nv = B.shape[1]
    u = v * dlt**2
    h4 = b * dlt**3
    h5 = c * dlt**4

    def constraints(mask, t):
        scale = 1 / (k + t * t)
        val = t * (w + t * t * (u - t * (h4 + t * h5)))
        return (
            np.c_[
                B[mask] * (t * t * scale)[mask, None], B[mask] * (k * scale)[mask, None]
            ],
            (val * scale)[mask],
        )

    t = np.sqrt(k * (4 * (1 + z) * p.c + (1 + s) * p.u).clip(min=0.00001))
    A = np.c_[B * 0, B]
    y = np.zeros(len(z))
    for T in [
        t,
        (1 + np.abs(b) / c * 0.6) / dlt.clip(min=0.002),
        np.ones_like(z) * 256,
    ]:
        X, Y = constraints(np.ones(len(z), bool), T)
        A = np.vstack([A, X])
        y = np.r_[y, Y]

    def minimizers(a):
        # Work in the actual (unscaled) frequency.
        sel = dlt > 0
        C = np.array([-w[sel], 2 * a[sel] / dlt[sel], -3 * v[sel], 4 * b[sel]]) / (
            5 * c
        )
        D = np.tile(np.diag([1.0, 1.0, 1.0], -1)[None, :, :], (C.shape[1], 1, 1))
        D[:, :, -1] = -C.T
        roots = np.linalg.eigvals(D)
        F = np.where((roots.real > 0) & (abs(roots.imag) < 1e-8), roots.real, 0)
        T = np.zeros((4, len(z)))
        T[:, sel] = F.T / dlt[sel]
        T[:, ~sel] = w[~sel].clip(min=0) / (2 * a[~sel].clip(min=1e-7))
        return T

    def cut(sol, tol=3e-9):
        a = B @ sol[:nv]
        d = B @ sol[nv:]
        T = minimizers(a)
        V = (T * (w + T * (-a + T * (u - T * (h4 + T * h5)))) - k * d) / (k + T * T)
        I = np.argmax(V, axis=0)
        V = V.max(axis=0)
        best = T[I, np.arange(len(z))]
        return constraints(V > tol, best), V.max(initial=0)

    return NS(
        s=s,
        z=z,
        dlt=dlt,
        nv=nv,
        A=A,
        y=y,
        cut=cut,
        T=np.r_[mx * 2, np.zeros(nv)],
        U=np.r_[m * (s + 1) / 2, np.zeros(nv)],
        D=np.r_[np.zeros(nv), m / 2],
        B=B,
    )


def resultant(k, l, m, n, p, q):
    A, B, C, D, E = l, 2 * m, 3 * n, 4 * p, 5 * q
    R, S, T, U, V = 5 * k, 4 * l, 3 * m, 2 * n, p
    a, b, c, d = B * R - A * S, C * R - A * T, D * R - A * U, E * R - A * V
    e, f, g = c + C * S - B * T, d + D * S - B * U, E * S - B * V
    h, i, j = g + D * T - C * U, E * T - C * V, E * U - D * V
    return (
        (a * e - b * b) * (h * j - i * i)
        - (a * f - b * c) * (f * j - i * g)
        + (a * g - b * d) * (f * i - h * g)
        + (b * f - c * e) * (c * j - i * d)
        - (b * g - d * e) * (c * i - h * d)
        + (c * g - d * f) * (c * g - d * f)
    )


def bounds(q, plus):
    x = Poly([0, 1])
    z = 1 - x * x if plus else x
    w, v, b = [
        Poly.read(4 * z, [96 * (u + (1 if plus else -1) * t) for u, t in q.F[j]])
        for j in [0, 2, 3]
    ]
    e = Poly(96 * int(q.F[4][0][0]))
    if plus:
        d = q.kd + x * Poly.read(z, q.d)
        a = q.ka + x * Poly.read(z, q.a)
        k = 8 * x * x * d
        f = [k, -w * x, a, -v * x, b * x, e * x]
    else:
        d = Poly.read(z, q.altD)
        a = Poly.read(z, q.altA)
        k = (8000 * (1 - z) + 4 * q.ref) * d
        f = [k, -w, a, -v, b, e]
    at = [sum(p.a) if plus else p.a[0] for p in f]
    start = at[0] * (1 - x) ** 5
    for j in range(1, 5):
        start += at[j] * x**j * (1 - x) ** (5 - j)
    start += at[5] * x**5
    return [d - 1, resultant(*f) - (x**8 if plus else 1)], [start - 1]


def certificate(rules, l, r):
    assert all(type(v) is int for p in rules for v in p.a)

    def rec(i, j):
        if all(p.ok(i, j) for p in rules):
            return []
        if j - i == 1:
            raise ArithmeticError((i, j, [p.ok(i, j) for p in rules]))
        m = (i + j) // 2
        return rec(i, m) + [m] + rec(m, j)

    degree = max(len(p.a) - 1 for p in rules)
    return (degree * 19 + 640, rec(l, r))


def confirm(q, plus, half=None):
    checks, base = bounds(q, plus)
    if plus:
        lo, hi = 65536 if half is False else 0, 65537 if half else 92682
    else:
        lo, hi = 0 if half else -65536, 1 if half is False else 65537
    c = certificate(checks, lo, hi)
    c = (c[0] + (76 if plus else 38), c[1])
    b = certificate(base, 0, 65537)
    return (c, b)


def signal(q):
    x = defaultdict(int)
    for k, L in q.F.items():
        if k == 4:
            for j, e, c in fourth():
                x[j, e] -= L[0][0] * c
            continue
        for m, row in enumerate(L):
            for b, coeff in enumerate(row):
                for j, e, c in assemble(k, m, b):
                    x[j, e] += (1 if k != 3 else -1) * coeff * c
    return x


def local_sum(data, words=words):
    x = defaultdict(int)
    for name, f in data.items():
        for a, w in zip(f, words):
            for j, t in paint(patches[name], w).items():
                x[j, 0] += int(a) * t
    return x


def find(j, n=14, d=None, points=None, slack=None, *, words=words, patch="arm star", trial=trial):
    p = priced(j, n, words, patch, trial)
    if d is None:
        d = 22 if j < 1000 else 18
    for size in [points] if points else [721, 611, 541, 801]:
        t = price_lp(p, n=d, points=size, build=blocklp, goal=lambda x: targets(x, words))
        if t is not None:
            break
    if t is None:
        raise ValueError("no candidate from HiGHS")
    for z in [slack] if slack is not None else [2e-6, 5e-6, 1e-5, 2e-5, 4e-5]:
        try:
            A = knot(t, slack=z, signal=signal, patch=lambda x: local_sum(x, words))
            U, D = confirm(A.q, True), confirm(A.q, False)
            for C in A.data.values():
                for i in range(8):
                    factor(C, i, words=words)
            print(
                "candidate",
                j,
                z,
                [(w, len(s)) for w, s in U + D],
                "floor",
                round(cover(A, A, trial=trial(j), degree=4, verbose=False), 8),
                flush=True,
            )
            return A
        except ArithmeticError as err:
            print("retry", j, z, err, flush=True)
    raise ValueError(j)


def generate(A, words=words, wide=False):
    q = A.q
    (u, s), (ub, sb) = confirm(q, True)
    (v, t), (vb, tb) = confirm(q, False)
    j = A.ref
    buf = f"""module

public import Bilayer.Quintic.Knot
public import Bilayer.Quintic.Block

@[expose] public section
noncomputable section

namespace Bilayer.Quintic.W{j}
open Bilayer.Dynamic Block Signal

/-! Generated by scripts/quintic.py. Each finite condition is checked in the kernel. -/

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

def Q : Weights :=
  {bands(q)}

def P : Price :=
  {price(q)}

def budget : Totals := ⟨{','.join(map(str,totals(q)))}⟩

theorem budget_ok : budget.check P := by decide +kernel

def E : ℤ := {q.F[4][0][0]}

theorem plus_ok : Upper P Q E := by
  apply upper (w:={u}) (s:={ls(s)}) (m:={ub}) (r:={ls(sb)}) <;> decide +kernel

theorem minus_ok : Lower P Q E := by
  apply lower (w:={v}) (s:={ls(t)}) (m:={vb}) (r:={ls(tb)})
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Totals.moves budget_ok

def kinetic : Lin :=
  {litLin(A.X)}

theorem kinetic_ok : bill Q E = kinetic := by
  exact eq_of_beq (by decide +kernel)

"""
    other = "plane" if "plane" in A.data else "star"
    if wide:
        buf = (
            buf.replace("Quintic.Block", "Wide.Block")
            .replace("Bilayer.Quintic.W", "Bilayer.Wide.W")
            .replace("scripts/quintic.py", "scripts/extended.py")
            .replace("Block Signal", "Block Signal Quintic")
            .replace("maxRecDepth 30000", "maxRecDepth 60000")
            .replace("maxHeartbeats 50000000", "maxHeartbeats 100000000")
        )
    for k in ("arm", other):
        buf += patchblock(k, A.data[k], words).replace(
            "Valid", "Wide.Ready" if wide else "Ready"
        )
    buf += f"""def patch : Lin :=
  {litLin(A.Y)}

theorem patch_eq : paired armC starC = patch := by
  exact eq_of_beq (by decide +kernel)

theorem patch_ok : Positive patch := by
  rw [← patch_eq]
  exact positive_pair armOK starOK

def remainder : Lin :=
  {litLin(A.L)}

def witness : Knot := ⟨{j},{A.K},{A.H},{A.cost},{A.extra},remainder⟩

theorem residue_eq : residue kinetic patch budget {A.H//24} = remainder := by
  exact eq_of_beq (by decide +kernel)

theorem holds : witness.Holds := by
  have he : point P Q budget kinetic patch {A.H//24} = witness := by
    rw [point,residue_eq]
    rfl
  rw [← he]
  exact certify (by decide) (by decide +kernel) (by decide +kernel)
    budget_ok plus_ok minus_ok kinetic_ok patch_ok

end Bilayer.Quintic.W{j}
"""
    if wide:
        buf = (
            buf.replace("end Bilayer.Quintic.W", "end Bilayer.Wide.W")
            .replace("paired armC starC", f"Wide.paired {other}Deck armC {other}C")
            .replace("positive_pair armOK starOK", f"Wide.positive_pair {other}Full armOK {other}OK")
        )
    return buf


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("nodes", type=int, nargs="+")
    parser.add_argument("--out", type=Path, default=Path("Bilayer/Quintic"))
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.write:
        args.out.mkdir(parents=True, exist_ok=True)
    previous = None
    for j in args.nodes:
        a = find(j)
        if previous and previous.ref < j and trial(previous.ref) == trial(j):
            print(
                "interval",
                previous.ref,
                j,
                cover(previous, a, trial=trial(j), degree=4, verbose=False),
                flush=True,
            )
        previous = a
        path = args.out / f"W{j}.lean"
        text = generate(a)
        if args.write:
            path.write_text(text)
        if text != path.read_text():
            raise RuntimeError(f"new witness differs at {j}")
        print("matched", path, flush=True)


if __name__ == "__main__":
    main()
