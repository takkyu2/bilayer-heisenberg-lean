"""Search for dual weights. The trusted checks are in Bilayer.Block and Bilayer.Dynamic."""

import sys, os, re

sys.path.insert(0, ".lake/numerics")
os.environ.update(
    {
        "OMP_NUM_THREADS": "1",
        "VECLIB_MAXIMUM_THREADS": "1",
        "OPENBLAS_NUM_THREADS": "1",
        "RAYON_NUM_THREADS": "1",
    }
)
import clarabel as cb
import numpy as np
import scipy.sparse as sp
from functools import lru_cache
from collections import defaultdict
from itertools import product, combinations
from pathlib import Path
from scripts.moments import slabel, flabel, assemble
from scripts.operators import arm10, star10, words, atom, basis4
from types import SimpleNamespace as NS

patches = {"arm": tuple(arm10), "star": tuple(star10)}


def frequencies(m2=(0, 0), m3=(2, 2), m0=(2, 2)):
    return tuple(
        (k, m, l)
        for k, D in [(0, m0), (2, m2), (3, m3)]
        for l in (0, 1)
        for m in range(D[l] + 1)
    )


@lru_cache(None)
def eqP(sites, w):
    i, j, k, l = w
    if i == j:
        return {0: 1.0}
    x, y, z, t = sites[i], sites[j], sites[k], sites[l]
    c = slabel(x, y)
    if k == l:
        return {0: 0.5, c: 0.5}
    d = slabel(z, t)
    a = {0: 0.25, c: 0.25, flabel(x, y, z, t): 0.25}
    a[d] = a.get(d, 0) + 0.25
    return a


@lru_cache(None)
def sectors(words=tuple(words)):
    out = []
    for d in range(8):
        B = np.array([atom(d, w) for w in words], float)
        scale = np.sqrt(B[0].diagonal())
        A = B / (scale[:, None] * scale)
        H = sum(atom(d, (i, j, 0, 0)) for i, j in combinations(range(10), 2)) / (
            scale[:, None] * scale
        )
        e, V = np.linalg.eigh(H)
        for eig in np.unique(e.round(5)):
            Z = V[:, abs(e - eig) < 1e-5]
            out.append(Z.T @ A @ Z)
    return out


class SDP:
    def __init__(self):
        self.m = 1
        self.rows = []
        self.names = {}

    def var(self, n=1):
        a = self.m
        self.m += n
        return np.arange(a, self.m)

    def add(self, v, kind, tag=None):
        if tag is not None:
            self.names[tag] = len(self.rows)
        self.rows.append((v, kind))

    def newPSD(self, n):
        i, j = np.tril_indices(n)
        r = self.var(len(i))
        V = np.zeros((n, n), dtype=int)
        V[i, j] = r
        V[j, i] = r
        self.add(
            sp.coo_matrix(
                (np.where(i == j, 1, np.sqrt(2)), (np.arange(len(i)), r)),
                shape=(len(i), self.m),
            ),
            "psd",
        )
        return V

    def blocks(self, B):
        T = []
        for b in B:
            n = b.shape[1]
            V = self.newPSD(n)
            i, j = np.tril_indices(n)
            T.append((b[:, i, j] * np.where(i == j, 1, 2), V[i, j]))
        t = np.zeros((len(B[0]), self.m))
        for v, inds in T:
            t[:, inds] = v
        return t

    def solve(self, obj, verbose=False, iters=90, tol=2e-9):
        T = self.m
        q = np.zeros(T)
        q[: len(obj)] = -obj
        rows, cols, vals = [], [], []
        cones = []
        rowsum = 0
        groups = []
        for v, kind in self.rows:
            z = sp.coo_matrix(v)
            n = z.shape[0]
            rows.extend(z.row + rowsum)
            cols.extend(z.col)
            vals.extend(z.data)
            groups.append(slice(rowsum, rowsum + n))
            rowsum += n
            if kind == "psd":
                l = round((np.sqrt(1 + 8 * n) - 1) / 2)
                assert l * (l + 1) == 2 * n
                cones.append(cb.PSDTriangleConeT(l))
            if kind == "p3":
                cones.extend(cb.PSDTriangleConeT(3) for _ in range(n // 6))
            if kind == "p2":
                cones.extend(cb.PSDTriangleConeT(2) for _ in range(n // 3))
            if kind == "eq":
                cones.append(cb.ZeroConeT(n))
            if kind == "ge":
                cones.append(cb.NonnegativeConeT(n))
        A = sp.coo_matrix((vals, (rows, cols)), shape=(rowsum, T)).tocsc()
        s = cb.DefaultSettings()
        s.max_threads = 1
        s.verbose = verbose
        s.max_iter = iters
        s.tol_gap_abs = s.tol_gap_rel = s.tol_feas = tol
        s.chordal_decomposition_enable = False
        if "m4" in self.names:
            s.static_regularization_constant = 1e-7
            s.dynamic_regularization_eps = 1e-9
        R = cb.DefaultSolver(
            sp.csc_matrix((T - 1, T - 1)),
            q[1:],
            -A[:, 1:],
            A[:, 0].toarray().ravel(),
            cones,
            s,
        ).solve()
        self.x = np.r_[1, R.x]
        self.y = {key: np.array(R.z)[groups[k]] for key, k in self.names.items()}
        self.result = R
        self.info = (
            str(R.status),
            round(R.obj_val, 8),
            T,
            rowsum,
            round(R.solve_time, 2),
        )
        return self.x


def grid(n, adjust=True):
    p, w = np.polynomial.legendre.leggauss(n)
    p = (p + 1) * np.pi / 2
    w = w / 2
    i, j = np.triu_indices(n)
    z = (np.cos(p[i]) + np.cos(p[j])) / 2
    W = w[i] * w[j] * np.where(i == j, 0.5, 1)
    if adjust:
        pole = (1 - z) ** (-0.5)
        W[0] += (1.2857647 / 2 - W @ pole) / pole[0]
    return np.tile(z, 2), np.repeat([1.0, -1.0], len(z)), np.tile(W, 2)


def floors(g):
    L = re.findall(
        r"verified(\d+) : Verified setting\d+ (\d+) (\d+)",
        Path("Bilayer/Sweep/Values.lean").read_text(),
    )
    return max(((int(a) + g * int(b)) / 1e8, int(j), int(a), int(b)) for j, a, b in L)


def propose(
    g,
    n=15,
    binding=None,
    F=None,
    patch="arm star",
    adjust=True,
    verbose=False,
    tol=5e-9,
    ext=True,
    words=words,
    extra=None,
):
    if F is None:
        F = frequencies()
    if binding is None:
        binding = floors(g)[0]
    patches0 = patch.split()
    z, s, W = grid(n, adjust)
    T = len(z)
    p = SDP()
    pk = p.var()[0]
    U = {k: p.var(T) for k in range(4)}
    ids = {0: 0}

    def ix(a):
        if a not in ids:
            ids[a] = p.var()[0]
        return ids[a]

    c = ix(27)
    r = ix(3)
    obj = np.zeros(p.m)
    obj[pk] = -1
    E = np.zeros(p.m)
    E[0] = -binding
    E[c] = -6 / 12
    E[r] = -g / 8
    p.add(E, "ge", "H")
    R = sp.lil_matrix((T, p.m))
    R[:, U[1]] = sp.eye(T)
    R[:, c] = 4 * (1 + z) / 12
    R[:, r] = g * (1 + s) / 12
    p.add(R, "eq", "m1")
    A = sp.lil_matrix((6 * T, p.m))
    A[::6, 0] = 1 / (2 * (4 - 4 * z + g * (1 - s)))
    for h, k in enumerate((0, 1, 1, 2, 3), 1):
        A[np.arange(h, 6 * T, 6), U[k]] = np.sqrt(2) if h in (1, 3, 4) else 1
    p.add(A, "p3")
    A = sp.lil_matrix((3 * T, p.m))
    for h, k in enumerate((0, 1, 2)):
        A[np.arange(h, 3 * T, 3), U[k]] = np.sqrt(2) if h == 1 else 1
    p.add(A, "p2")
    for k, m, l in F:
        co = defaultdict(float)
        for a, q, t in assemble(k, m, l):
            co[ix(a)] += g**q * t / (96 * 4**m)
        v = np.zeros(p.m)
        v[U[k]] = -W * z**m * s**l
        if k == 0:
            v[pk] = -1
        for i, t in co.items():
            v[i] = t
        p.add(v, "eq", (k, m, l))
    for P in patches0:
        S = patches[P]
        use = [j for j, w in enumerate(words) if ext or w in basis4(S)]
        assign = [{ix(a): u for a, u in eqP(S, words[j]).items()} for j in use]
        B = p.blocks(sectors(tuple(words)))
        R = -B[use]
        for i, t in enumerate(assign):
            for j, a in t.items():
                R[i, j] = a
        p.add(R, "eq", P)
    if extra is not None:
        extra(g, p, ids, ix, U, pk, s, z, W)
    p.solve(obj, verbose, tol=tol)
    p.g = g
    p.E = binding
    p.F = F
    p.pk = pk
    p.patches = patches0
    p.ids = ids
    p.z = z
    p.s = s
    p.W = W
    p.U = U
    p.c = -p.x[c] / 12
    p.v = -p.x[r] / 12
    p.u = g * p.v
    p.selectors = {
        P: [j for j, w in enumerate(words) if ext or w in basis4(patches[P])]
        for P in patches0
    }
    p.q = {}
    for P in patches0:
        p.q[P] = np.zeros(len(words))
        p.q[P][p.selectors[P]] = p.y[P]
    p.polys = {
        k: np.zeros((2, 1 + max(m for a, m, l in F if a == k)))
        for k in {a for a, m, l in F}
    }
    for k, m, l in F:
        p.polys[k][l, m] = p.y[k, m, l][0] * (1 if k == 3 else -1)
    p.H = p.y["H"][0]
    p.a = -p.y["m1"] / W
    print(
        g,
        p.info,
        np.round([binding, p.c, p.v, p.x[pk], p.H, p.polys[0].sum()], 7),
        flush=True,
    )
    return p


def integer_coeff(q, den=2**40, margin=3e-8):
    return (
        np.rint(q * den).astype(np.int64)
        + np.r_[int(np.ceil(margin * den)), np.zeros(len(q) - 1, dtype=np.int64)]
    )


def factor(c, d, s=2**30, maximum=2**38, words=words):
    M = np.einsum("i,ijk->jk", c, np.array([atom(d, w) for w in words], dtype=np.int64))
    return factor_matrix(M, s, maximum)


def factor_matrix(M, s=2**30, maximum=2**38):
    """Propose a signed forty-bit square root and an integer error radius."""
    r = len(M)
    assert np.array_equal(M.T, M)
    E = np.linalg.eigvalsh(M)
    if E[0] <= 0:
        raise ArithmeticError(E[0])
    while s * M.max().astype(float) > maximum**2:
        s //= 2
    for step in [0.2, 0.5, 0.8]:
        eps = int(step * E.min() * s / r)
        Y = np.linalg.cholesky(M.astype(float) * s - float(r * eps) * np.eye(r))
        Y = np.rint(Y).astype(np.int64)
        assert abs(Y).max() < 2**39
        R = (
            M.astype(object) * s
            - r * eps * np.eye(r, dtype=object)
            - Y.astype(object) @ Y.T.astype(object)
        )
        if abs(R).max() <= eps:
            break
    else:
        raise ArithmeticError((abs(R).max(), eps, E.min(), M.max(), r))
    rows = [sum((int(x) + 2**39) << (40 * k) for k, x in enumerate(row)) for row in Y]
    return s, eps, rows


def lean_factor(c, d, words=words):
    s, e, rows = factor(c, d, words=words)
    return f"⟨{s},{e},\n  [" + ",\n   ".join(hex(x) for x in rows) + "]⟩"


def ls(L):
    return "[" + ",".join(str(int(j)) for j in L) + "]"


from scripts.angles import opt, upper_trial

from scipy.optimize import linprog
from numpy.polynomial.chebyshev import chebvander
from scripts.order import moments, pole0, pole1, integ

R = 96 * 2**36


def local(p, polys=None, q=None, H=None):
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
    for P in p.patches:
        for w, y in zip(words, q[P]):
            for a, x in eqP(patches[P], w).items():
                res[a] -= y * x
    res[27] += H / 2
    res[3] += H * p.g / 8
    return res


def targets(p):
    res = local(p)
    return -12 * res[27], -12 * res[3] / p.g, res[0] + p.H * p.E


def rounded(p):
    return {
        k: np.round(M * R / (96 * 4 ** np.arange(M.shape[1])))
        * (96 * 4 ** np.arange(M.shape[1]))
        / R
        for k, M in p.polys.items()
    }


def blocklp(p, s, n, lo, points, polys, extra=False, flex=False):
    M, Z = moments(n)
    z = np.cos(np.linspace(0, np.pi, points))
    if s == 1:
        z = np.r_[z, 1 - (92682 / 65536) ** 2]
        dlt = np.sqrt(1 - z)
        B = np.c_[chebvander(z, n) * dlt[:, None], np.ones(len(z))]
        m = np.r_[M, pole0]
        mx = np.r_[M + Z, pole0 + pole1]
        k = 8.0
    else:
        z = np.r_[z, 1 + 1 / 65536]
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
    assert b.min() > 0
    nv = B.shape[1]
    pos = w > 0
    neg = ~pos
    # at negative weights set the cubic discriminant positive
    h = v[neg] / (2 * b[neg]) + np.cbrt(-w[neg] / (2 * b[neg]))
    if flex:
        # A negative v permits a negative first guess. Start on the
        # positive branch of the cubic and give Newton more iterations.
        h = np.maximum(h, np.cbrt(-w[neg] / (2 * b[neg])))
    for _ in range(25 if flex else 12):
        h -= (h * h * (2 * b[neg] * h - v[neg]) + w[neg]) / (
            2 * h * (3 * b[neg] * h - v[neg])
        )
    f = h * (2 * v[neg] - 3 * b[neg] * h) * dlt[neg]
    t = np.sqrt(k * (4 * (1 + z) * p.c + (1 + s) * p.u).clip(min=0.000001))
    disc = v * v - 16 * b * b * w / v
    double = pos & (dlt * t * (v / (2 * b) - dlt * t) >= w / v) & (disc >= 0)
    ts = np.where(
        double, 4 * b * w / v / (v + np.sqrt(disc.clip(min=0))) / dlt.clip(min=1e-20), t
    )
    tl = np.where(
        double, (v + np.sqrt(disc.clip(min=0))) / (4 * b) / dlt.clip(min=1e-20), t
    )
    u = v * dlt**2
    h4 = b * dlt**3

    def constraints(mask, t):
        scale = 1 / (k + t * t)
        return (
            np.c_[
                B[mask] * (t * t * scale)[mask, None], B[mask] * (k * scale)[mask, None]
            ],
            (t * (w + t * t * (u - t * h4)) * scale)[mask],
        )

    A = np.vstack([np.c_[B[neg], B[neg] * 0], np.c_[B * 0, B]])
    y = np.r_[f, np.zeros(len(z))]
    for mask, r in [(pos, ts), (double, tl)]:
        X, Y = constraints(mask, r)
        A = np.vstack([A, X])
        y = np.r_[y, Y]

    def cut(sol, tol=3e-9):
        a = B @ sol[:nv]
        d = B @ sol[nv:]
        T = np.array([ts, tl, ts * 0.5, tl * 1.15])
        # A quartic may have two minima at positive frequencies.
        # Probe from the far side and near zero as well. This affects only
        # discovery. The kernel checks all nonnegative real frequencies.
        if extra:
            far = np.maximum(u, 0) / h4.clip(min=1e-20) + np.cbrt(
                w.clip(min=0) / h4.clip(min=1e-20)
            )
            T = np.array([ts, tl, ts * 0.5, tl * 1.15, far, 0.05 * ts])
        for i in range(16):
            h = w + T * (-2 * a + T * (3 * u - 4 * T * h4))
            r = 2 * a + T * (-6 * u + 12 * T * h4)
            T = np.where((r > 0) & (h > -T * r), T + h / r.clip(min=1e-16), T * 1.1)
        V = (T * (w + T * (-a + T * (u - T * h4))) - k * d) / (k + T * T)
        I = np.argmax(V, axis=0)
        V = V.max(axis=0)
        T = T[I, np.arange(len(I))]
        mask = pos & (V > tol)
        return constraints(mask, T), V[pos].max(initial=-1.0)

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


def price_lp(
    p, n=12, lo=None, points=301, verbose=False, link=True, extra=False, flex=False,
    build=blocklp, goal=targets,
):
    if lo is None:
        lo = p.g
    polys = rounded(p)
    tt, uu, dd = goal(p)
    plus, minus = [build(p, s, n, lo, points, polys, extra, flex) for s in (1, -1)]
    A = sp.block_diag([plus.A, minus.A]).tocsr().toarray()
    y = np.r_[plus.y, minus.y]
    T, U, D = (np.r_[getattr(plus, v), getattr(minus, v)] for v in ("T", "U", "D"))
    for j in range(24):
        opt = linprog(
            D if link else D + p.c * T + p.u * U,
            -A,
            -y,
            [T, U] if link else None,
            [tt, uu] if link else None,
            bounds=(None, None),
            method="highs",
            options=dict(
                primal_feasibility_tolerance=1e-9,
                dual_feasibility_tolerance=1e-9,
                threads=1,
            ),
        )
        if not opt.success:
            print("failed:", opt.message)
            break
        plus.x = opt.x[: 2 * plus.nv]
        minus.x = opt.x[2 * plus.nv :]
        (P, pv), vp = plus.cut(plus.x)
        (M, mv), vm = minus.cut(minus.x)
        gap = dd - D @ opt.x - p.c * (T @ opt.x - tt) - p.u * (U @ opt.x - uu)
        if verbose:
            print(j, len(y), gap, vp, vm, flush=True)
        if not len(pv) + len(mv):
            break
        A = np.vstack([A, sp.block_diag([P, M]).toarray()])
        y = np.r_[y, pv, mv]
    if opt.success:
        print(
            "LP",
            p.g,
            n,
            j,
            "TU",
            round(tt, 6),
            round(uu, 6),
            "cost",
            round(D @ opt.x, 8),
            "gap",
            round(gap, 8),
            "minus",
            round(minus.D @ minus.x, 8),
            flush=True,
        )
        return NS(
            p=p,
            n=n,
            lo=lo,
            T=T @ opt.x,
            U=U @ opt.x,
            D=D @ opt.x,
            gap=gap,
            plus=plus,
            minus=minus,
            polys=polys,
        )


from math import comb, ceil, floor
from fractions import Fraction as Fr
from itertools import zip_longest


class Poly:
    def __init__(self, x):
        if isinstance(x, Poly):
            self.a = x.a
        elif isinstance(x, list):
            self.a = x
        else:
            self.a = [int(x)]

    def __add__(self, v):
        return Poly([a + b for a, b in zip_longest(self.a, Poly(v).a, fillvalue=0)])

    __radd__ = __add__

    def __neg__(self):
        return Poly([-a for a in self.a])

    def __sub__(self, v):
        return self + -Poly(v)

    def __rsub__(self, v):
        return Poly(v) + -self

    def __mul__(self, v):
        # Mixed signed values beyond int64 can turn an implicit array into float64.
        u = np.array(self.a, dtype=object)
        w = np.array(Poly(v).a, dtype=object)
        return Poly(np.convolve(u, w).tolist())

    __rmul__ = __mul__

    def __pow__(self, n):
        return self if n == 1 else self * (self ** (n - 1))

    @staticmethod
    def read(t, y):
        f = Poly(0)
        for a in reversed(y):
            f = int(a) + t * f
        return f

    @staticmethod
    @lru_cache(None)
    def denom(n):
        return [comb(n, j) << (16 * n) for j in range(n + 1)]

    def ok(self, l, r):
        a = [self.a[-1]]
        for n, c in enumerate(reversed(self.a[:-1]), 1):
            a = [i * l + j * r for i, j in zip(a + [0], [0] + a)]
            if c:
                a = [i + j * c for i, j in zip(a, self.denom(n))]
        return min(a) >= 0


def roundpoly(co, scale=None, slack=0):
    if scale is None:
        scale = R
    y = [round(a * scale) for a in co]
    y[0] += ceil(slack * scale)
    p = [0] * len(y)
    a, b = [1], [0, 1]
    for u in y:
        for j, k in enumerate(a):
            p[j] += u * k
        a, b = b, [x - y for x, y in zip([0] + [2 * v for v in b], a + [0, 0])]
    return p


def rounded_row(t, slack=5e-6):
    h = t.n + 1
    ka = round((t.plus.x[h] + slack) * R)
    kd = round((t.plus.x[-1] + slack) * R)
    a = roundpoly(t.plus.x[:h])
    d = roundpoly(t.plus.x[h + 1 : -1])
    altA = roundpoly(t.minus.x[:h], slack=slack)
    altD = roundpoly(t.minus.x[h:], R / 1000, slack)
    s = round(t.lo * 1000)
    assert abs(t.lo - s / 1000) < 1.0e-9
    F = {
        k: [
            (round(u * R / (96 * 4**i)), round(v * R / (96 * 4**i)))
            for i, (u, v) in enumerate(M.T)
        ]
        for k, M in t.polys.items()
    }
    return NS(a=a, d=d, ka=ka, kd=kd, altA=altA, altD=altD, ref=s, F=F)


def build_test(q, plus, flex=False):
    x = Poly([0, 1])
    z = 1 - x * x if plus else x
    w, v, b = [
        Poly.read(4 * z, [96 * (l + (1 if plus else -1) * r) for l, r in q.F[k]])
        for k in (0, 2, 3)
    ]
    bound = b - 1
    if plus:
        a = q.ka + x * Poly.read(z, q.a)
        d = q.kd + x * Poly.read(z, q.d)
        w, v, b = w * x, v * x, b * x
        c = 8 * x * x * d
    else:
        a = Poly.read(z, q.altA)
        d = Poly.read(z, q.altD)
        c = (8000 * (1 - z) + 4 * q.ref) * d
    i = v**2 - 3 * b * a
    j = -2 * v**3 + 9 * b * v * a - 27 * b**2 * w
    cubic = [-w, (4 * b * a - v**2, [v, j, j**2 - 4 * i**3])]
    if flex:
        cubic = [-w, (4 * b * a - v**2, [-v, a], [j, j**2 - 4 * i**3])]
    Q = 4 * b * c
    h = 2 * Q + v * w
    i = a**2 + 3 * (Q - v * w)
    j = -2 * a**3 + 9 * a * (v * w - Q) + 27 * (a * Q - b * w**2 - c * v**2)
    f = 8 * b * a - 3 * v**2
    quartic = [
        a,
        i,
        (j, 4 * i**3 - j**2),
        (f, 16 * b**2 * i - f**2),
        (4 * a**2 * Q - h**2, [h, 9 * Q - a**2]),
    ]
    return [bound, d - 1, (cubic, quartic)]


def split_row(q, plus, w=None, flex=False):
    rules = build_test(q, plus, flex)

    def test(f, l, r):
        if isinstance(f, Poly):
            return f.ok(l, r)
        return (all if isinstance(f, list) else any)(test(g, l, r) for g in f)

    def detail(f, l, r):
        if isinstance(f, Poly):
            return f.ok(l, r)
        return type(f)(detail(g, l, r) for g in f)

    def degree(f):
        if isinstance(f, Poly):
            return len(f.a) - 1
        return max(degree(t) for t in f)

    def rec(l, r):
        if test(rules, l, r):
            return []
        if r == l + 1:
            raise ArithmeticError((plus, l / 65536, detail(rules, l, r)))
        m = (l + r) // 2
        return rec(l, m) + [m] + rec(m, r)

    d = 65536
    l, r = (0, 92682) if plus else (-d, d + 1)
    if w is None:
        w = degree(rules) * 19 + 470
    return w, rec(l, r)


def bands(q):
    def band(k):
        return "[" + ",".join(f"({a},{b})" for a, b in q.F[k]) + "]"

    return "⟨" + ",\n   ".join(band(k) for k in (0, 2, 3)) + "⟩"


def price(q):
    return (
        "⟨"
        + ",\n   ".join(
            [
                ls(q.a),
                ls(q.d),
                str(q.ka) + "," + str(q.kd),
                ls(q.altA),
                ls(q.altD),
                str(q.ref),
            ]
        )
        + "⟩"
    )


def sample(q):
    u, s = split_row(q, True)
    v, t = split_row(q, False)
    return f"""def Q : Weights :=
  {bands(q)}
def P' : Price :=
  {price(q)}
set_option maxRecDepth 20000
set_option maxHeartbeats 50000000
theorem checkUp : Price.Upper P' Q := by
  apply Price.upper (w:={u}) (s:={ls(s)})
  decide +kernel
theorem checkDown : Price.Lower P' Q := by
  apply Price.lower (w:={v}) (s:={ls(t)})
  · decide +kernel
  · norm_num [Price.ratio,P']
"""


from scripts.patches import columns


def totals(q):
    def up(f):
        return floor(f) + 1

    def plain(f, k):
        return up(integ(f) + k * Fr(1285765, 1000000))

    def slant(f, k):
        return up(integ(f) + integ(f, 1) + k * Fr(161344, 100000))

    return (
        plain(q.a, q.ka),
        slant(q.a, q.ka),
        slant(q.altA, 0),
        plain(q.d, q.kd),
        plain(q.altD, 0),
    )


def local_sum(data):
    x = defaultdict(int)
    for name, f in data.items():
        for a, col in zip(f, columns(patches[name])):
            for j, t in col.items():
                x[j, 0] += int(a) * t
    return x


def signal_sum(q):
    x = defaultdict(int)
    for k, L in q.F.items():
        for m, row in enumerate(L):
            for b, coeff in enumerate(row):
                for j, e, c in assemble(k, m, b):
                    x[j, e] += (1 if k != 3 else -1) * coeff * c
    return x


def knot(t, slack=2e-6, margin=5e-8, signal=signal_sum, patch=local_sum):
    q = rounded_row(t, slack)
    assert min(q.ka, q.kd) >= 0
    u, a, b, d, r = totals(q)
    data = {k: integer_coeff(v, R // 16, margin) for k, v in t.p.q.items()}
    H = round(t.p.H * R)
    X = signal(q)
    Y = patch(data)
    L = defaultdict(int)
    for key, v in X.items():
        L[key] += 24 * v
    for key, v in Y.items():
        L[key] -= 24 * v
    L[27, 0] += 4 * (a + b) + 12 * H
    L[3, 1] += 2 * u + 3 * H
    K = sum(24 * 96 * (x + y) * 4**i for i, (x, y) in enumerate(q.F[0]))
    return NS(
        ref=q.ref,
        K=K,
        H=24 * H,
        cost=12 * d,
        extra=12000 * r,
        L={j: a for j, a in L.items() if a},
        q=q,
        X=X,
        Y=Y,
        data=data,
    )


unit = 10**8


def adjust(A, e, t, b, l, r, hi):
    T = defaultdict(int)
    for k, c in A.L.items():
        T[k] += l * unit * c
    T[0, 0] += l * (A.H * e - unit * (A.cost + A.extra) - b * A.K)
    T[0, 1] += l * A.H * t
    if hi:
        T[0, 0] -= r * unit * A.extra
        T[0, 1] += 1000 * unit * A.extra
    return T


def bern(T, l, r, j, degree=3):
    C = defaultdict(int)
    for (k, m), c in T.items():
        C[k] += (
            c
            * 1000 ** (degree - m)
            * sum(
                comb(m, h) * comb(degree - m, j - h) * l ** (m - h) * r**h
                for h in range(m + 1)
                if 0 <= j - h <= degree - m
            )
        )
    return C


def cover(A, B, b=0, l=None, r=None, trial=None, verbose=True, degree=3):
    if l is None:
        l = A.ref
    if r is None:
        r = B.ref
    if trial is None:
        e, t, _ = opt((l + r) / 2000)
    else:
        e, t = trial
    a = adjust(A, e, t, b, l, r, False)
    c = adjust(B, e, t, b, l, r, True)
    out = []
    for j in range(degree + 2):
        Z = bern(a, l, r, j, degree)
        for x, y in bern(c, l, r, j - 1, degree).items():
            Z[x] += y
        D = comb(degree + 1, j) * 1000**degree * l * unit * 24 * R
        base = Z[0] / D
        err = sum(abs(v) * (3 if k % 2 else 9) for k, v in Z.items() if k) / D
        out.append((base, err, base - err))
    if verbose:
        print(l, r, np.array(out).round(7), flush=True)
    return min(a[2] for a in out)


import warnings

warnings.filterwarnings("ignore", message="Unrecognized options")
choices = [
    (205, 19),
    (208, 17),
    (215, 14),
    (225, 12),
    (250, 12),
    (300, 12),
    (415, 10),
    (1220, 10),
    (1370, 10),
    (1500, 12),
    (1535, 13),
    (1550, 17),
]


def angle(x):
    a = (
        Path("Bilayer/Sweep/Values.lean").read_text()
        + Path("Bilayer/Sweep/Refined.lean").read_text()
    )
    names = re.findall(r"verified(\d+) : Verified setting\d+ (\d+) (\d+)", a)
    return max(
        ((int(e) + x * int(t)) / 1e8, int(j), int(e), int(t)) for j, e, t in names
    )


# The second family uses the range-three trial of scripts/range.py.
long_nodes = [
    (186, 21),
    (187, 21),
    (190, 19),
    (197, 19),
    (211, 17),
    (1564, 17),
    (1580, 16),
    (1591, 18),
    (1607, 21),
]


def calc(j, d, ng=14, points=801, extended=False):
    g = j / 1000
    if extended:
        e, t = (66081235, 9237784) if j < 1000 else (56429911, 20424075)
        binding = (e + g * t) / 10**8
    else:
        binding = upper_trial(g)
    p = propose(g, n=ng, F=frequencies((1, 0)), binding=binding)
    t = price_lp(p, n=d, points=points, extra=extended and j not in {1580})
    for slack in [2.0e-6, 5.0e-6, 1.0e-5, 2.0e-5, 4.0e-5]:
        try:
            B = knot(t, slack=slack)
            r = split_row(B.q, True)[1]
            u = split_row(B.q, False)[1]
            for c in B.data.values():
                for k in range(8):
                    factor(c, k)
            print("done", j, d, slack, len(r), len(u), flush=True)
            return B
        except ArithmeticError as e:
            print(e, flush=True)
    raise ValueError(j)


def verify_range(A, B, m=0):
    _, j, e, t = angle((A.ref + B.ref) / 2000)
    margin = cover(A, B, m, trial=(e, t), verbose=False)
    print("cover", A.ref, B.ref, j, round(margin, 9), flush=True)
    return margin


def patchblock(k, c, words=words):
    buf = f"def {k}C : List ℤ :=\n  " + ls(c) + "\n\n"
    for i in range(8):
        buf += f"def {k}{i} : Factor :=\n  {lean_factor(c,i,words)}\n\n"
    buf += f"def {k}Map : ℕ → Factor\n"
    for i in range(8):
        buf += f"  | {i if i<7 else '_'} => {k}{i}\n"
    buf += f"""
theorem {k}OK : Valid {k}C {k}Map := by
  unfold Valid
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

"""
    return buf


def litLin(L):
    rows = [f"({i},{j},{int(c)})" for (i, j), c in sorted(L.items()) if c]
    return (
        "["
        + ",\n   ".join(",".join(rows[i : i + 4]) for i in range(0, len(rows), 4))
        + "]"
    )


def generate(A, flex=False):
    q = A.q
    u, s = split_row(q, True, flex=flex)
    v, t = split_row(q, False, flex=flex)
    j = A.ref
    buf = f"""module

public import Bilayer.Signal.Knot

@[expose] public section
noncomputable section

namespace Bilayer.Signal.W{j}
open Bilayer.Dynamic Block Block.Exchange

/-! Generated by scripts/dual.py. Each finite condition is checked in the kernel. -/

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

def Q : Weights :=
  {bands(q)}

def P : Price :=
  {price(q)}

def budget : Totals := ⟨{','.join(map(str,totals(q)))}⟩

theorem budget_ok : budget.check P := by decide +kernel

theorem plus_ok : P.Upper Q := by
  apply Price.upper (w:={u}) (s:={ls(s)})
  decide +kernel

theorem minus_ok : P.Lower Q := by
  apply Price.lower (w:={v}) (s:={ls(t)})
  · decide +kernel
  · exact Totals.moves budget_ok

def kinetic : Lin :=
  {litLin(A.X)}

theorem kinetic_ok : moments Q = kinetic := by
  exact eq_of_beq (by decide +kernel)

"""
    for k in ("arm", "star"):
        buf += patchblock(k, A.data[k])
    buf += f"""def patch : Lin :=
  {litLin(A.Y)}

theorem patch_eq : pairOf armC starC = patch := by
  exact eq_of_beq (by decide +kernel)

theorem patch_ok : Positive patch := by
  rw [← patch_eq]
  exact pair armOK starOK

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
  exact point_holds (by decide) (by decide +kernel) (by decide +kernel)
    budget_ok plus_ok minus_ok kinetic_ok patch_ok

end Bilayer.Signal.W{j}
"""
    if flex:
        buf = buf.replace(
            "public import Bilayer.Signal.Knot",
            "public import Bilayer.Signal.Knot\npublic import Bilayer.Signal.Expanded",
        )
        buf = buf.replace("  apply Price.upper", "  apply Price.high").replace(
            "  apply Price.lower", "  apply Price.low"
        )
        buf = buf.replace(
            "moments Q = kinetic := by",
            "moments Q = kinetic := by\n  rw [Height.expanded_eq]",
        )
    return buf


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("nodes", nargs="*", type=int)
    parser.add_argument("--long", action="store_true", help="use the range-three trial")
    args = parser.parse_args()
    prev = None
    for j, d in long_nodes if args.long else choices:
        if args.nodes and j not in args.nodes:
            continue
        B = calc(j, d, extended=args.long)
        dest = Path(f"Bilayer/Signal/W{j}.lean")
        dest.write_text(generate(B))
        print(dest, dest.stat().st_size, flush=True)
        if not args.long and prev is not None:
            verify_range(prev, B)
        prev = B
