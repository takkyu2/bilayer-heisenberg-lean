"""Propose bilayer moment tables by expanding Pauli words. No solver required.

The independent Lean verification uses swap commutators and shared endpoints.
The dyadic arithmetic, scalar projection and interpolation here are untrusted.
Run from the Lake project root.
"""

from pathlib import Path
from functools import lru_cache
from collections import defaultdict

root = (0, 0, 0)
east = (1, 0, 0)
north = (0, 1, 0)
rung = (0, 0, 1)
dirs = [east, north, (-1, 0, 0), (0, -1, 0), rung]
hub = [root] + dirs


def move(r, s):
    return r[0] + s[0], r[1] + s[1], r[2] ^ s[2]


def ball(d):
    return [
        (i, j, l)
        for i in range(d + 1)
        for j in range(i + 1)
        for l in range(2)
        if i + j + l <= d
    ]


def orbit(s):
    a, b, z = s
    return {
        (u * i, v * j, z) for i, j in [(a, b), (b, a)] for u in [1, -1] for v in [1, -1]
    }


def dist(r, s=root):
    return abs(r[0] - s[0]) + abs(r[1] - s[1]) + (r[2] ^ s[2])


def rel(r, s=root):
    return (*sorted([abs(r[i] - s[i]) for i in [0, 1]], reverse=True), r[2] ^ s[2])


def sign(s):
    return (-1) ** sum(s)


@lru_cache(maxsize=80000)
def canon4(a, b, c, d):
    def base(i, u, v, s):
        x = min(k[0] for k in [a, b, c, d])

        def f(p):
            return (u * p[i], v * p[1 - i], p[2] ^ s)

        x, y = min(u * p[i] for p in [a, b, c, d]), min(
            v * p[1 - i] for p in [a, b, c, d]
        )

        def part(p):
            return (u * p[i] - x, v * p[1 - i] - y, p[2] ^ s)

        return tuple(
            sorted(
                [tuple(sorted([part(a), part(b)])), tuple(sorted([part(c), part(d)]))]
            )
        )

    return min(
        base(i, u, v, s)
        for i in range(2)
        for s in range(2)
        for u in [1, -1]
        for v in [1, -1]
    )


def term(c, *w):
    return {tuple(sorted(w)): c}


def scale(v, p):
    return {k: v * w for k, w in p.items() if v * w}


def reduceP(w):
    x = {}
    f = 1
    for r, a in w:
        b = x.pop(r, 0)
        if not b:
            x[r] = a
        elif a != b:
            f *= 1j if b % 3 + 1 == a else -1j
            x[r] = 6 - b - a
    return f, tuple(sorted(x.items()))


def add(*polys):
    d = defaultdict(complex)
    for p in polys:
        for w, v in p.items():
            d[w] += v
    return {w: v for w, v in d.items() if abs(v) > 1e-13}


def prod(a, b, comm=False):
    d = defaultdict(complex)
    for u, x in a.items():
        for v, y in b.items():
            t, w = reduceP(u + v)
            if comm:
                if t.imag:
                    d[w] += 2 * t * x * y
            else:
                d[w] += t * x * y
    return {w: v for w, v in d.items() if abs(v) > 1e-13}


def comm(a, b):
    return prod(a, b, True)


def dag(a):
    return {w: v.conjugate() for w, v in a.items()}


def pos(a, l):
    return {tuple(sorted((move(r, l), i) for r, i in w)): v for w, v in a.items()}


def one(r):
    return term(1, (r, 1))


def dot(r, s):
    return add(*(term(1, (r, j), (s, j)) for j in [1, 2, 3]))


def cross(r, s):
    return add(term(1j, (r, 2), (s, 3)), term(-1j, (r, 3), (s, 2)))


def spin2(r, s):
    return add(term(1, (r, 2), (s, 3)), term(1, (r, 3), (s, 2)))


def local(p, g):
    d = defaultdict(complex)
    for w, a in p.items():
        R = [r for r, i in w]
        for r in R:
            for s in dirs:
                t = move(r, s)
                if t in R and t < r:
                    continue
                for u, v in comm(dot(r, t), {w: a}).items():
                    d[u] += v * (g if s == rung else 1) / 4
    return {w: v for w, v in d.items() if abs(v) > 1e-12}


def current(g):
    return local(term(0.5, (root, 1)), g)


def mom(g, r, j):
    u = term(0.5, (root, 1))
    v = u
    for _ in range(j // 2):
        v = local(v, g)
    t = local(v, g) if j % 2 else v
    w = prod(dag(pos(v, r)), t, comm=j % 2)
    return scale(sign(r) * (0.5 if j % 2 else 1), w)


from fractions import Fraction as Q
import itertools as it


def pair(a, b):
    return a + b * b if a < b else a * a + a + b


def zig(x):
    return 2 * abs(x) - (x < 0)


def addr(u):
    return 2 * pair(zig(u[0]), zig(u[1])) + (sum(u) % 2)


def frame(x, y=root, z=root):
    def row(v):
        a = next((w for w in v if w), 0)
        if a < 0:
            v = [-w for w in v]
        i, j, k = map(zig, v)
        return pair(i, pair(j, k)), tuple(v)

    a, b = sorted((row(v) for v in zip(*[u[:2] for u in [x, y, z]])), reverse=True)
    return [addr((p, q, l[2])) for p, q, l in zip(a[1], b[1], [x, y, z])]


def delta(x, y):
    return (y[0] - x[0], y[1] - x[1], x[2] ^ y[2])


@lru_cache(None)
def slabel(i, j=root):
    return 2 * frame(delta(i, j))[0] + 1


@lru_cache(None)
def flabel(i, j, k, l):
    labels = []
    for a, b, c in it.product(range(2), repeat=3):
        p, q = ((i, j), (k, l))[:: 1 - 2 * c]
        r, s = p[:: 1 - 2 * a]
        t, u = q[:: 1 - 2 * b]
        x, y, z = frame(delta(r, s), delta(r, t), delta(r, u))
        labels.append(2 * pair(x, pair(y, z)) + 2)
    return min(labels)


def radial_pts(m, b):
    d = defaultdict(int)
    for w in it.product(dirs[:4], repeat=m):
        r = (0, 0, b)
        for s in w:
            r = move(r, s)
        d[rel(r)] += 1
    return d


def scalar_words(H):
    d = defaultdict(Q)
    for w, v in H.items():
        if not v.real:
            continue
        v = Q(v.real)
        if not w:
            d[0] += v
            continue
        a = sorted(
            ([r for r, i in w if i == k] for k in [1, 2, 3]), key=len, reverse=True
        )
        if any(len(s) % 2 for s in a):
            continue
        if len(w) == 2:
            d[slabel(*a[0])] += v / 3
            continue
        assert len(w) == 4
        i, j, k, l = a[0] + a[1]
        if not a[1]:
            for z in (flabel(i, j, k, l), flabel(i, k, j, l), flabel(i, l, j, k)):
                d[z] += v / 15
        else:
            for f, z in zip(
                [4, -1, -1],
                (flabel(i, j, k, l), flabel(i, k, j, l), flabel(i, l, j, k)),
            ):
                d[z] += f * v / 30
    return d


@lru_cache(None)
def scalar_mom(g, s, k):
    return scalar_words(mom(g, s, k))


def eval_row(g, k, m, b):
    d = defaultdict(Q)
    for r, num in radial_pts(m, b).items():
        for a, v in scalar_mom(g, r, k).items():
            d[a] += 96 * num * v
    return d


@lru_cache(None)
def assemble(k, m, b):
    p, q, r, s = [eval_row(g, k, m, b) for g in (0, 1, -1, 2)]
    L = []
    for i in sorted(set(p) | set(q) | set(r) | set(s)):
        y = (r[i] + q[i]) / 2 - p[i]
        t = (q[i] - r[i]) / 2
        z = (s[i] - p[i] - 4 * y - 2 * t) / 6
        for j, v in enumerate([p[i], t - z, y, z]):
            if v:
                assert int(v) == v
                L.append((i, j, int(v)))
    return L


def point(k, x, y, h):
    r = (x, y, h ^ ((x + y) % 2))
    p, q, r1, s = (
        {a: 96 * sign(r) * v for a, v in scalar_mom(g, r, k).items()}
        for g in (0, 1, -1, 2)
    )
    out = []
    for i in sorted(set(p) | set(q) | set(r1) | set(s)):
        a, b, c, d = [m.get(i, Q(0)) for m in (p, q, r1, s)]
        T = (c + b) / 2 - a
        U = (b - c) / 2
        Z = (d - a - 4 * T - 2 * U) / 6
        for j, v in enumerate([a, U - Z, T, Z]):
            if v:
                assert int(v) == v
                out.append((i, j, int(v)))
    return out


points = {
    (k, x, y, h): point(k, x, y, h)
    for k in [2, 3]
    for x, y in ((0, 0), (1, 0), (2, 0), (1, 1))
    for h in range(2)
}


def literal(v):
    lines = [
        ", ".join("(" + ",".join(map(str, t)) + ")" for t in v[i : i + 4])
        for i in range(0, len(v), 4)
    ]
    return "[" + ",\n      ".join(lines) + "]"


def key(w):
    return "".join(map(str, w))


def address(w):
    k, x, y, h = w
    return f"({k},(({x},{y}),{str(bool(h)).lower()}))"


def displacements():
    buf = """module

public import Bilayer.Dynamic.Radial

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Memoizing the eight displacements at each frequency order -/

namespace Lin

set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

def base (p : ℕ × Addr) :=
  if p.1 = 0 then mul 8 (s p.2 home)
  else if p.1 = 2 then mul 2 (compact (ztwo p.2))
  else compact (zthree p.2)

"""
    for w in sorted(points):
        i = key(w)
        buf += f"""def p{i} : Lin :=
  {literal(points[w])}

theorem check{i} : base {address(w)} = p{i} := by
  exact eq_of_beq (by decide +kernel)

"""
    buf += "def lookup (p : ℕ × Addr) :=\n"
    for w in sorted(points):
        buf += f"  if p = {address(w)} then p{key(w)} else\n"
    buf += "  base p\n\ntheorem lookup_step {p x : ℕ × Addr} {w v : Lin}\n    (hw : base x = w) (hv : v = base p) : (if p = x then w else v) = base p := by\n  split\n  next h => exact hw.symm.trans (congrArg base h.symm)\n  next => exact hv\n\ntheorem lookup_eq (p : ℕ × Addr) : lookup p = base p := by\n  unfold lookup\n"
    for w in sorted(points):
        buf += f"  refine lookup_step check{key(w)} ?_\n"
    return (
        buf
        + """  rfl

def byLocals (k : ℕ) : ℕ → Addr → Lin
  | 0, x => lookup (k,orient (preferred x home home) x)
  | m+1, x => mul (-1) (byLocals k m (join x east) ++ byLocals k m (join x north) ++
      byLocals k m (join x west) ++ byLocals k m (join x south))

theorem radialLocals (k m : ℕ) (x : Addr) : radialLin k m x = byLocals k m x := by
  induction m generalizing x with
  | zero => rw [byLocals,lookup_eq]; rfl
  | succ m ih => simp only [radialLin,byLocals,ih]

def fast (k m : ℕ) (b : Bool) :=
  compact (if b then mul (-1) (byLocals k m vertical) else byLocals k m home)

theorem fast_eq (k m : ℕ) (b : Bool) : row k m b = fast k m b := by
  simp only [row,fast,radialLocals]

end Lin
end Bilayer.Dynamic
"""
    )


def tables():
    buf = """module

public import Bilayer.Dynamic.Points

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Integer moment tables. Checked against the bilayer expansion. -/

namespace Lin

set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

"""
    for k in [0, 2, 3]:
        for m in range(5 if k == 0 else 3):
            for b in range(2):
                i = key((k, m, b))
                buf += f"""def r{i} : Lin :=
  {literal(assemble(k,m,b))}

theorem table{i} : row {k} {m} {str(bool(b)).lower()} = r{i} := by
  rw [fast_eq]
  exact eq_of_beq (by decide +kernel)

"""
    return buf + "end Lin\nend Bilayer.Dynamic\n"


def higher():
    buf = """module

public import Bilayer.Signal.Filter

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Signal
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


open Lin
namespace Height

set_option maxRecDepth 35000
set_option maxHeartbeats 45000000

"""
    k = m = 3
    for b in range(2):
        i = key((k, m, b))
        buf += f"""def r{i} : Lin :=
  {literal(assemble(k,m,b))}

theorem table{i} : row {k} {m} {str(bool(b)).lower()} = r{i} := by
  rw [fast_eq]
  exact eq_of_beq (by decide +kernel)

"""
    return buf + "end Height\nend Bilayer.Signal\n"


if __name__ == "__main__":
    dst = Path("Bilayer/Dynamic")
    (dst / "Points.lean").write_text(displacements())
    (dst / "Tables.lean").write_text(tables())
    (dst.parent / "Signal" / "Height.lean").write_text(higher())
