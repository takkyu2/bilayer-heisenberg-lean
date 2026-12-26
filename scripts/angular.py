"""Angular certificates for both layer characters."""

from collections import defaultdict
from math import comb
from fractions import Fraction as Fr
from functools import lru_cache
from types import SimpleNamespace as NS
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
from scripts import station as st, dual as dl, quintic as qt
from scripts.moments import scalar_mom, dirs, move, rel
from scripts.dual import R
from scripts.wide import words


@lru_cache(None)
def local_moms(k, R):
    a, b, c, d = [scalar_mom(g, R, k) for g in [0, 1, -1, 2]]
    L = []
    for i in sorted(set(a) | set(b) | set(c) | set(d)):
        y = (c[i] + b[i]) / 2 - a[i]
        t = (b[i] - c[i]) / 2
        z = (d[i] - a[i] - 4 * y - 2 * t) / 6
        for j, v in enumerate([a[i], t - z, y, z]):
            if v:
                L.append((i, j, float(v)))
    return L


@lru_cache(None)
def lookup(k, m, l, shape):
    start = {(0, 0, l): 1}
    for b in [True, True] + [False] * m:
        d = defaultdict(int)
        for w, t in start.items():
            for r in dirs[:4]:
                d[move(w, r)] += t * (-1 if b and r[1] else 1)
        start = d
    out = defaultdict(float)
    for w, t in start.items():
        for i, j, f in local_moms(k, rel(w)):
            out[i, j] += t * f / 4 ** (m + 2)
    return out


def model(j, n=11, orders=(2, -1, 2), relax=True, third=4, patch=None, sharp=False):
    grid = dl.grid
    a, w = np.polynomial.legendre.leggauss(n)
    c = np.cos((a + 1) * np.pi / 2)
    i, h = np.triu_indices(n)
    Y = np.tile(((c[i] - c[h]) / 2) ** 2, 2)
    z, s, W = grid(n)
    if relax:
        cap = (1 - abs(z)) ** 2 if sharp else 1 - z * z
        Y = Y / cap
        sel = Y > 1e-10
        z, s, W, Y = (
            np.r_[z, z[sel]],
            np.r_[s, s[sel]],
            np.r_[W * (1 - Y), W[sel] * Y[sel]],
            np.r_[z * 0, cap[sel]],
        )
    angular = [
        (k, m, l)
        for k, mx in zip((0, 2, 3), orders)
        for l in (0, 1)
        for m in range(mx + 1)
    ]

    def add(g, p, ids, ix, U, pk, s, z, W):
        for k, m, l in angular:
            co = defaultdict(float)
            for (a, j), v in lookup(k, m, l, "ang").items():
                co[ix(a)] += g**j * v
            v = np.zeros(p.m)
            v[U[k]] = -W * z**m * s**l * Y
            for i, t in co.items():
                v[i] = t
            p.add(v, "eq", ("ang", k, m, l))
        if patch is not None:
            patch.insert(g, p, ix, ids)
        st.augmented(g, p, ids, ix, U, pk, s, z, W)
        if hasattr(patch, "further"):
            patch.further(g, p, ix, ids)

    g = j / 1000
    e, u = st.trial(j)
    try:
        dl.grid = lambda n, adjust: (z, s, W)
        p = dl.propose(
            g,
            n=n,
            binding=(e + g * u) / 1e8,
            extra=add,
            F=dl.frequencies(
                (2, 1) if orders[1] < 0 else (orders[1]+2,)*2,
                (third, third), (4, 4),
            ),
            words=words,
            patch="arm plane" if j < 1000 else "arm star",
        )
    finally:
        dl.grid = grid
    p.polys[4] = np.array([[p.y["m4"][0]], [0.0]])
    p.adjust = -p.y["row"][0]
    p.new_patch = patch
    p.sharp = sharp
    p.Y = Y
    p.angular = angular
    p.addition = {k: np.zeros_like(a) for k, a in p.polys.items()}
    for k, m, l in angular:
        p.addition[k][l, m] = p.y["ang", k, m, l][0] * (1 if k == 3 else -1)
    return p


def target(p):
    local = qt.local(p, words=words)
    for i, d, q in st.constraint:
        local[i] += p.adjust * p.g**d * q
    for k, m, l in p.angular:
        b = p.addition[k][l, m] * (-1 if k == 3 else 1)
        for (i, d), v in lookup(k, m, l, "ang").items():
            local[i] += b * v * p.g**d
    if p.new_patch is not None:
        p.new_patch.subtract(p, local)
    print(
        "res", max(abs(v) for i, v in local.items() if i not in (0, 3, 27)), flush=True
    )
    return -12 * local[27], -12 * local[3] / p.g, local[0] + p.H * p.E


@lru_cache(None)
def moments(n):
    x, w = (2 * np.arange(n + 4) + 1) / (n + 4) - 1, np.ones(n + 4) * 2 / (n + 4)
    c = np.cos((x + 1) * np.pi / 2)
    z = (c[:, None] + c) / 2
    y = ((c[:, None] - c) / 2) ** 2
    A = np.polynomial.chebyshev.chebvander(z, n)

    def avg(t):
        return (t[:, :, None] * A).sum(axis=(0, 1))

    m = w[:, None] * w / 4 * y
    return avg(m), avg(m * z)


def solve(p, n=22, points=391):
    lo = p.g
    polys = dl.rounded(p)
    delta = {
        k: 16 * v
        for k, v in dl.rounded(
            NS(polys={k: a / 16 for k, a in p.addition.items()})
        ).items()
    }
    def end(half):
        if half is None:
            return {k: v + delta[k] - np.roll(delta[k], 2, axis=1) if k in (0, 2, 3)
                    else v for k, v in polys.items()}
        sg = -1 if half else 1
        return {k: v + delta[k] + 2*sg*np.roll(delta[k], 1, axis=1)
                + np.roll(delta[k], 2, axis=1) if k in (0, 2, 3)
                else v for k, v in polys.items()}

    tt, uu, dd = target(p)
    blocks = [qt.blocklp(p, s, n, lo, points, polys) for s in (1, -1)]
    x0, x1 = blocks
    halves = [False, True] if p.sharp else [None]
    for half in halves:
        more = end(half)
        blocks.extend(qt.blocklp(p, s, n, lo, points, more, half=half) for s in (1, -1))
    h = n + 1
    m, mx = moments(n)
    for t, b in enumerate(blocks):
        nv = b.nv
        T = np.zeros(nv * 2)
        U = T.copy()
        D = T.copy()
        T[:h] = 2 * (m + mx)
        U[:h] = (b.s + 1) / 2 * m
        D[nv : nv + h] = m / 2
        if t >= 2:
            b.T = T
            b.U = U
            b.D = D
        else:
            pass
    T, U, D = [np.concatenate([getattr(b, k) for b in blocks]) for k in ("T", "U", "D")]
    from numpy.polynomial.chebyshev import chebmul

    one = np.eye(h)
    def shift(half):
        weight = [0.5, 0, -0.5] if half is None else [1.5, -2 if half else 2, 0.5]
        mat = np.array(
            [np.pad(t, (0, h - len(t))) for e in one[:-2] for t in [chebmul(e, weight)]]
        ).T
        zero = np.vstack([mat, np.zeros(h - 2)])
        return sp.block_diag([zero, zero, mat, mat]).toarray()

    Bs = [shift(b) for b in halves]
    L = 4 * h + 2
    rem = np.r_[
        np.arange(h - 2),
        h + 1 + np.arange(h - 2),
        2 * h + 2 + np.arange(h - 2),
        3 * h + 2 + np.arange(h - 2),
    ]
    AA = np.block([[np.eye(L), np.zeros_like(Bs[0])]] + [[np.eye(L), b] for b in Bs])
    T, U, D = (np.r_[t[:L], t[L:][rem]] for t in (T, U, D))
    A = sp.block_diag([b.A for b in blocks]).tocsr()
    y = np.concatenate([b.y for b in blocks])
    for j in range(30):
        opt = linprog(
            D,
            -(A @ sp.csr_matrix(AA)),
            -y,
            [T, U],
            [tt, uu],
            bounds=(None, None),
            method="highs",
            options=dict(
                primal_feasibility_tolerance=2e-8,
                dual_feasibility_tolerance=1e-8,
                threads=1,
            ),
        )
        if not opt.success:
            print(opt.message, flush=True)
            return
        rows = []
        cost = []
        offset = 0
        for b in blocks:
            b.x = (AA @ opt.x)[offset : offset + 2 * b.nv]
            offset += 2 * b.nv
            (P, v), _ = b.cut(b.x, 3e-8)
            rows.append(P)
            cost.append(v)
        if not sum(map(len, cost)):
            break
        A = sp.vstack([A, sp.block_diag(rows)], format="csr")
        y = np.r_[y, np.concatenate(cost)]
    print("LP", p.g, n, j, round(dd - opt.fun, 8), flush=True)
    return NS(
        p=p,
        n=n,
        lo=lo,
        gap=dd - opt.fun,
        polys=polys,
        plus=x0,
        minus=x1,
        cost=opt.x[L:],
    )


def momentY(j):
    if j % 2:
        return Fr(0)
    return Fr(comb(j, j // 2) ** 2, 4**j * (j + 2) ** 2)


def prices(c):
    def integral(f, slant):
        return int(
            sum(v * (momentY(j) + slant * momentY(j + 1)) for j, v in enumerate(f)) // 1
            + 1
        )

    return (
        integral(c.a, 0),
        integral(c.a, 1),
        integral(c.altA, 1),
        integral(c.d, 0),
        integral(c.altD, 0),
    )


def angularrows(w):
    D = defaultdict(int)
    for k in (0, 2, 3):
        for m, row in enumerate(w.F[k]):
            for l, x in enumerate(row):
                if not x:
                    continue
                for (a, j), t in lookup(k, m, l, "ang").items():
                    y = 96 * 4 ** (m + 2) * t
                    assert abs(y - round(y)) < 1e-7
                    D[a, j] += (1 if k != 3 else -1) * round(y) * x
    return D


def certified(t, slack=2e-6):
    p = t.p
    A = st.certificate(t, slack)
    q = A.q
    a, d, b, h = np.split(t.cost, 4)
    c = NS(
        a=dl.roundpoly(a),
        d=dl.roundpoly(d),
        altA=dl.roundpoly(b),
        altD=dl.roundpoly(h, R / 1000),
    )
    A.c = c
    W = NS(
        F={
            k: [
                tuple(round(x * R / (96 * 4 ** (i + 2))) for x in pair)
                for i, pair in enumerate(p.addition[k].T[:-2])
            ]
            for k in (0, 2, 3)
        }
    )
    if not any(k == 2 for k, _, _ in p.angular):
        W.F[2] = []
    A.W = W
    A.L = defaultdict(int, A.L)
    A.X = defaultdict(int, A.X)
    for (i, j), v in angularrows(W).items():
        A.X[i, j] += v
        A.L[i, j] += 24 * v
    u, m, n, y, z = prices(c)
    A.L[27, 0] += 4 * (m + n)
    A.L[3, 1] += 2 * u
    A.cost += 12 * y
    A.extra += 12000 * z

    def end(half):
        y1, y2 = (0, -1) if half is None else (-2 if half else 2, 1)
        u = NS(**vars(q))
        for k in ["a", "d", "altA", "altD"]:
            v, a = getattr(q, k), getattr(c, k)
            assert len(v) == len(a) + 2
            lifted = [x + f + y1*g + y2*h for x, f, g, h in
                      zip(v, a+[0, 0], [0]+a+[0], [0, 0]+a)]
            setattr(u, k, lifted)

        def tilt(k):
            if k == 4 or not W.F[k]:
                return q.F[k]
            v = W.F[k]
            z = [(0, 0)]
            return [(a + 16*c + 4*y1*x + y2*e, b + 16*d + 4*y1*y + y2*f)
                    for (a,b),(c,d),(x,y),(e,f) in zip(q.F[k], v+2*z, z+v+z, 2*z+v)]

        u.F = {k: tilt(k) for k in q.F}
        return u

    A.tops = {half: end(half) for half in ([False, True] if p.sharp else [None])}
    for b in (True, False):
        qt.confirm(q, b)
        for half, u in A.tops.items():
            qt.confirm(u, b, half)
    for m in A.data.values():
        for i in range(8):
            dl.factor(m, i, words=words)
    return A


def find(j, n=14, d=24):
    p = model(j, n=n)
    for size in ([461, 601] if j == 85 else [217, 289, 361, 461]):
        t = solve(p, n=d, points=size)
        if t is not None:
            break
    if t is None:
        raise ValueError(j)
    for slack in [4e-6, 1e-5, 2e-5, 4e-5, 8e-5, 1.6e-4]:
        try:
            A = certified(t, slack)
            score = qt.cover(A, A, trial=st.trial(j), degree=4, verbose=False)
            print("candidate", j, "slack", slack, "floor", score, flush=True)
            return A
        except ArithmeticError as err:
            print("retry", j, slack, str(err)[:80], flush=True)
    raise ValueError(j)


def spectral_tests(tops):
    if None in tops:
        (u, sp), (ub, sb) = qt.confirm(tops[None], True)
        (v, sm), (vb, tb) = qt.confirm(tops[None], False)
        return f"""theorem upper_ok : Upper (endpoint P D) (lifted Q W) E := by
  apply upper (w:={u}) (s:={dl.ls(sp)}) (m:={ub}) (r:={dl.ls(sb)}) <;> decide +kernel

theorem lower_ok : Lower (endpoint P D) (lifted Q W) E := by
  apply lower (w:={v}) (s:={dl.ls(sm)}) (m:={vb}) (r:={dl.ls(tb)})
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change 0 < P.ratio
    exact Totals.moves budget_ok

"""

    parts = []
    for name, plus in (("upper", True), ("lower", False)):
        parts.append(f"""theorem {name}_ok : ∀ b, Angular.Sharp.{name.capitalize()} b
    (Angular.Sharp.endpoint b P D) (Angular.Sharp.lifted b Q W) E := by
  intro b
  cases b""")
        for half in [False, True]:
            (u, sp), (v, sb) = qt.confirm(tops[half], plus, half)
            parts.append(f"""  · apply Angular.Sharp.{name} (w:={u}) (s:={dl.ls(sp)})
      (m:={v}) (r:={dl.ls(sb)})""")
            parts.extend(["    · decide +kernel"] * 3)
            if not plus:
                parts.append("    · change 0 < P.ratio\n      exact Totals.moves budget_ok")
        parts.append("")
    return "\n".join(parts)+"\n"


def generate(A):
    s = (
        st.generate(A)
        .replace("Bilayer.Station.", "Bilayer.Angular.")
        .replace("scripts/station.py", "scripts/angular.py")
    )
    s = s.replace("def budget :", "def basic :").replace("budget.check", "basic.check")
    sh = A.c
    extra = f"""def W : Weights :=
  {dl.bands(A.W)}

def D : Shift :=
  ⟨{dl.ls(sh.a)},
   {dl.ls(sh.d)},
   {dl.ls(sh.altA)},
   {dl.ls(sh.altD)}⟩

def additional : Totals := ⟨{','.join(map(str,prices(sh)))}⟩

def budget : Totals := combine basic additional

theorem shift_ok : Angular.check additional D := by decide +kernel

{spectral_tests(A.tops)}"""
    return (
        s.replace("def kinetic :", extra + "def kinetic :")
        .replace("account Q E", "account Q W E")
        .replace(
            "budget_ok plus_ok minus_ok kinetic_ok",
            "(by decide +kernel) budget_ok shift_ok plus_ok minus_ok upper_ok lower_ok kinetic_ok",
        )
    )


def run(j):
    a = find(j)
    return a, generate(a)


def main():
    from pathlib import Path
    import argparse
    from concurrent.futures import ProcessPoolExecutor

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("nodes", type=int, nargs="+")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--out", type=Path, default=Path("Bilayer/Angular"))
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.write:
        args.out.mkdir(parents=True, exist_ok=True)
    prev = None
    with ProcessPoolExecutor(max_workers=args.jobs) as executor:
        for a, s in executor.map(run, args.nodes):
            j = a.ref
            if prev and prev.ref < j and st.trial(prev.ref) == st.trial(j):
                print(
                    "interval",
                    prev.ref,
                    j,
                    qt.cover(prev, a, trial=st.trial(j), degree=4, verbose=False),
                    flush=True,
                )
            path = args.out / f"W{j}.lean"
            if args.write:
                path.write_text(s)
            if path.read_text() != s:
                raise ValueError(path)
            print("matched", path, flush=True)
            prev = a


if __name__ == "__main__":
    main()
