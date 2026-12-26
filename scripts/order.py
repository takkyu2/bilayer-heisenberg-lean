"""Generate optional rational polynomial witnesses for the order proof.

Run in the Lake project. The kernel checks the committed Lean witnesses.
This floating-point search is outside the dependency graph of the theorems.
"""

from pathlib import Path
import argparse

import numpy as np
from math import comb
from scipy.optimize import linprog
from numpy.polynomial.chebyshev import chebvander
from functools import lru_cache


@lru_cache(None)
def moments(n):
    # Chebyshev moments via Gaussian quadrature
    x = np.cos(np.arange(n + 2) * np.pi / (n + 2) + 0.5 * np.pi / (n + 2))
    z = (x[:, None] + x[None, :]).flatten() / 2
    V = chebvander(z, n)
    return V.mean(axis=0), (V * z[:, None]).mean(axis=0)


@lru_cache(None)
def table(n, npts):
    # Uniform angular grid for the candidate search
    t = np.sqrt(2) * np.sin(np.linspace(0, np.pi / 2, npts))
    z = 1 - t * t
    z[-1] = -1
    # Bound the whole last half-open cell, including the small overshoot.
    z = np.r_[z, 65537 / 65536, 1 - (92682 / 65536) ** 2]
    t = np.r_[t, 1e-30, 92682 / 65536]
    A = chebvander(z, n)
    return t, z, A


pole0 = 1.285765
pole1 = 1.285765 - 0.95809


def upper(g, b, C, D, c, x, cross, n=20, npts=1001, safety=1e-6):
    M, Z = moments(n)
    t, z, A = table(n, npts)
    Wp = ((4 * z + 1) ** 2 + 4 * (b + cross) * z + C + D).clip(min=0)
    A0 = 2 * (1 + z) * c + x
    f = Wp / (4 * np.sqrt(A0))
    f[-2] = 0
    r = linprog(
        np.r_[2 * c * (M + Z) + x * M, 2 * c * (pole0 + pole1) + x * pole0],
        -np.c_[A * t[:, None], np.ones(z.size)],
        -f,
        bounds=[(None, None)] * (n + 1) + [(0, None)],
        method="highs",
    )
    assert r.success
    p = r.x[:-1].copy()
    K = r.x[-1] + safety
    Wm = ((4 * z - 1) ** 2 + 4 * (b - cross) * z - C + D).clip(min=0)
    f = Wm * np.sqrt((1 + z).clip(min=0) / (8 * c * (1 - z + g / 2)))
    m = linprog(M, -A[:-1], -f[:-1], bounds=(None, None), method="highs")
    assert m.success
    m = m.x.copy()
    m[0] += safety
    T = (2 * ((M + Z) @ p + (pole0 + pole1) * K) + M @ m) / 2
    U = (M @ p + pole0 * K) / 2
    R = c * T + x * U
    return T, U, R, p, K, m


N = 10**8


def polyrnd(coeffs):
    # exact rounding in monomial basis after integer Chebyshev rounding
    vals = [round(a * N) for a in coeffs]
    p = [0] * len(vals)
    a, b = [1], [0, 1]
    for u in vals:
        for j, k in enumerate(a):
            p[j] += u * k
        a, b = b, [x - y for x, y in zip([0] + [2 * v for v in b], a + [0, 0])]
    return p


def shape(av):
    # Choose the other local coefficients just inside the three active constraints.
    d = round(N * av)
    x = Fr(d, N)
    assert x >= 4
    y = 2 * x * (x - 2) / (x - 3)
    e = ceil(np.sqrt(float(y)) * N) + 10
    j = ceil(N * (2 * x + 2 - Fr(e, N) ** 2))
    v = 3 * d - 6 * N + j
    assert (6 * N - j) * 2 * d >= 6 * e * e
    return d, e, v, j


def data(g, b, C, D, c, x, av, n=16, **kw):
    d, e, v, j = shape(av)
    cross = (d - e - 2 * N) / N
    h = upper(g, b, C, D, c, x, cross, n, **kw)
    p, K, m = h[-3:]
    return [round(a * N) for a in [g, b, C, D, c, x, K]] + [
        polyrnd(p),
        polyrnd(m),
        d,
        e,
        v,
        j,
    ]


def pval(P, U, V):
    s = 0
    for i, q in enumerate(reversed(P)):
        s = q * V ** (i + 1) + U * s
    return s


def signs(row, plus, B, l, r, d):
    lo, b, c, a, h, w, k, p, m, av, mix, _, _ = row
    cross = av - mix - 2 * N
    x = l + B * r
    y = d * (1 + B)
    if plus:
        u = y * y - x * x
        v = y * y
        t = k * y * v ** len(p) + x * pval(p, u, v)
        f = N * (4 * u + v) ** 2 + 4 * (b + cross) * u * v + (c + a) * v * v
        j = 16 * (2 * h * (u + v) + w * v) * t * t - N * f * f * v ** (2 * len(p) - 2)
    else:
        t = pval(m, x, y)
        f = N * (4 * x - y) ** 2 + 4 * (b - cross) * x * y + (a - c) * y * y
        j = 4 * h * (2 * N * (y - x) + lo * y) * t * t - N * N * (
            y + x
        ) * f * f * y ** (2 * len(m) - 4)
    return t, -f, j


def partition(row, plus, d=None, w=None):
    n = len(row[7 if plus else 8]) - 1
    if d is None:
        d = 65536
    if w is None:
        w = ((4 * n + 8) if plus else (2 * n + 5)) * (d.bit_length() + 3) + 200
    B = 2 ** (w + 1)
    mask = 2**w * ((B ** (4 * n + 20) - 1) // (B - 1))

    def positive(number):
        return number >= 0 and (number & mask) == 0

    def rec(a, b):
        t, f, j = signs(row, plus, B, a, b, d)
        if positive(t) and (positive(f) or positive(j)):
            return []
        if b == a + 1:
            raise ValueError((plus, "failed", a / d, [positive(x) for x in [t, f, j]]))
        c = (a + b) // 2
        return rec(a, c) + [c] + rec(c, b)

    a, b = (0, int(np.sqrt(2) * d) + 1) if plus else (-d, d + 1)
    return w, a, b, d, rec(a, b)


from fractions import Fraction as Fr
from math import floor, ceil


def integ(v, j=0):
    return sum(
        a * Fr(comb(i, i // 2) ** 2, 4**i) for i, a in enumerate(v, j) if i % 2 == 0
    )


def cost(row):
    _, _, _, _, _, _, k, p, m = row[:9]
    u = floor(integ(p) + k * Fr(1285765, 1000000)) + 1
    t = floor(integ(p) + integ(p, 1) + k * Fr(161344, 100000)) + 1
    a = ceil(integ(m))
    return u, t, a


def coeff(row):
    u, t, a = cost(row)
    lo, b, c, d, h, r, k = [Fr(i, N) for i in row[:7]]
    T = Fr(2 * t + a, 2 * N)
    U = Fr(u, 2 * N)
    av, mix, v, j = [Fr(i, N) for i in row[9:]]
    H = (4 * (av + mix) + 4 * b - T) / 6
    return (
        H,
        d / 4 + (1 - v) / 4 + j / 3 - T * h - U * r,
        v + c,
        U + Fr(3, 2) * H,
        17 + 4 * (av - mix) + 4 * b + c + d,
    )


def audit(row, g, E=None):
    H, K, F, R, W = coeff(row)
    if E is None:
        E = Fr(152341, 1000000) * (4 + g)
    return float((H * E + K) / W), float(F - R * g)


def tuned(lo, g, p, n=16, safety=0.0001, npts=2001):
    av, b, c, d, h, r = p
    kwargs = dict(n=n, safety=safety, npts=npts)
    for i in range(8):
        row = data(lo, b, c, d, h, r, av, **kwargs)
        rho, gap = audit(row, g)
        if 0 < gap < 0.000005:
            break
        c += 0.000002 - gap
    else:
        raise ValueError(("tune failed", p, rho, gap))
    return row


def leanRow(row, name):
    a, b, c = cost(row)
    w, _, _, _, s = partition(row, True)
    v, _, _, _, t = partition(row, False)
    return (
        f"""def {name} : Row := ⟨"""
        + ",".join(str(x) for x in row)
        + f"""⟩

theorem {name}_holds : ({name}.line {a} {b} {c}).Holds := by
  apply Row.holds
  · norm_num [Row.Local,Order.Angular.Fits,{name},val,unit]
  apply Row.verified (w:={w}) (v:={v}) (s:={s}) (t:={t})
  decide +kernel

"""
    )


params = {
    0.34: (4.414926, 2.496993, 0.466095, -0.198189, 0.111222, 0.014772),
    0.36: (4.447264, 2.506753, 0.498, -0.189016, 0.111165, 0.016434),
    0.38: (4.4777, 2.517619, 0.548253, -0.163617, 0.111105, 0.018134),
    0.4: (4.50909, 2.526676, 0.598659, -0.130485, 0.111033, 0.019897),
    0.42: (4.543909, 2.513561, 0.62869, -0.13779, 0.110933, 0.021797),
    0.44: (4.578657, 2.52987, 0.67555, -0.108878, 0.110828, 0.023734),
    0.46: (4.614554, 2.516111, 0.711979, -0.093848, 0.110719, 0.02571),
    0.48: (4.65186, 2.514872, 0.751846, -0.091846, 0.110575, 0.027847),
    0.5: (4.690497, 2.502217, 0.786695, -0.088664, 0.110435, 0.029988),
    0.52: (4.725249, 2.512389, 0.856962, -0.050537, 0.110291, 0.032165),
    0.54: (4.764162, 2.519653, 0.911653, -0.03504, 0.110116, 0.034484),
    0.56: (4.803972, 2.532295, 0.971298, -0.002322, 0.109945, 0.036815),
    0.58: (4.845537, 2.532339, 1.02326, 0.023261, 0.109751, 0.039253),
    0.6: (4.887784, 2.54292, 1.083895, 0.083895, 0.109517, 0.041887),
    0.62: (4.932134, 2.552118, 1.141411, 0.141411, 0.109277, 0.044539),
    0.64: (4.983419, 2.545466, 1.16687, 0.166869, 0.109005, 0.047354),
    0.66: (5.032957, 2.559054, 1.219457, 0.210173, 0.108736, 0.050181),
    0.68: (5.077444, 2.550815, 1.287531, 0.236556, 0.108491, 0.052931),
    0.7: (5.120589, 2.563112, 1.379975, 0.29237, 0.108229, 0.055757),
    0.72: (5.174355, 2.559041, 1.425763, 0.293885, 0.107923, 0.058796),
    0.74: (5.225498, 2.577308, 1.504297, 0.360878, 0.107626, 0.06179),
    0.76: (5.276694, 2.567327, 1.570179, 0.387768, 0.107299, 0.064962),
    0.78: (5.332169, 2.548739, 1.620039, 0.39801, 0.10695, 0.068228),
    0.8: (5.388119, 2.547375, 1.687557, 0.452605, 0.106601, 0.071513),
    0.82: (5.441994, 2.559667, 1.780256, 0.536221, 0.106259, 0.074791),
    0.84: (5.502482, 2.568646, 1.854372, 0.589268, 0.105849, 0.07836),
    0.86: (5.561301, 2.575018, 1.94013, 0.634543, 0.105476, 0.081802),
    0.88: (5.623221, 2.572621, 2.015213, 0.668503, 0.105052, 0.085468),
    0.9: (5.687754, 2.565796, 2.085127, 0.698999, 0.104628, 0.089155),
    0.92: (5.747891, 2.546928, 2.165015, 0.764461, 0.104166, 0.093025),
    0.94: (5.814725, 2.588524, 2.287132, 0.849279, 0.103759, 0.09667),
    0.96: (5.882758, 2.599622, 2.385608, 0.929642, 0.103304, 0.100543),
    0.98: (5.957994, 2.58345, 2.443314, 0.978158, 0.102777, 0.10472),
    1.0: (6.027889, 2.565528, 2.522646, 1.013575, 0.102305, 0.108702),
    1.02: (6.097588, 2.592475, 2.656262, 1.136303, 0.101828, 0.11272),
    1.04: (6.172807, 2.591707, 2.753164, 1.18061, 0.101309, 0.116924),
    1.06: (6.254858, 2.625453, 2.877008, 1.282327, 0.100717, 0.121447),
    1.08: (6.333891, 2.645391, 3.003998, 1.392723, 0.100153, 0.125871),
    1.1: (6.41007, 2.662153, 3.144221, 1.496345, 0.099634, 0.130147),
    1.12: (6.494092, 2.616506, 3.197981, 1.517906, 0.098991, 0.134923),
    1.14: (6.579372, 2.624702, 3.320038, 1.591609, 0.098371, 0.139631),
    1.16: (6.6693, 2.688431, 3.509367, 1.768594, 0.097818, 0.144098),
    1.18: (6.757716, 2.730488, 3.686908, 1.930645, 0.097204, 0.148821),
    1.2: (6.856201, 2.735872, 3.803552, 2.059283, 0.096532, 0.153799),
    1.22: (6.949883, 2.775167, 3.986256, 2.212009, 0.09587, 0.158751),
    1.24: (7.047072, 2.779362, 4.124256, 2.321759, 0.095216, 0.1637),
    1.26: (7.141807, 2.804595, 4.30647, 2.464305, 0.094567, 0.168642),
    1.28: (7.246386, 2.851288, 4.5081, 2.651301, 0.093868, 0.173809),
    1.3: (7.353709, 2.901956, 4.721859, 2.857706, 0.09311, 0.179228),
    1.32: (7.455316, 2.927092, 4.922199, 2.99249, 0.092443, 0.184302),
    1.34: (7.561512, 2.966523, 5.146278, 3.196969, 0.091745, 0.18952),
}


def guess(g):
    t = list(params)
    return tuple(np.interp(g, t, list(i)) for i in zip(*params.values()))


# Lower bounds on a pair of bond expectations in Sweep/Values.lean.
# The source of these constants is checked independently by the kernel.
settings = [
    [380, 65202444, 11001054],
    [520, 64713244, 12088477],
    [740, 63645563, 13784826],
    [980, 62079424, 15607185],
    [1180, 60470836, 17097093],
    [1280, 59566389, 17832522],
]


def trial(g):
    i, e, b = max(settings, key=lambda a: a[1] + a[2] * g)
    return i, 0, Fr(e, 10**8), Fr(b, 10**8)


def block(name, left, right, degree, den, **kw):
    l = Fr(left, 1000)
    r = Fr(right, 1000)
    a, _, e, t = trial(float((l + r) / 2))
    lo = tuned(float(l), float(l), guess(float(l)), degree, **kw)
    hi = tuned(float(l), float(r), guess(float(r)), degree, **kw)
    H, K, F, R, W = coeff(lo)
    h, k, f, z, w = coeff(hi)
    E = e + t * l
    G = e + t * r
    assert min(H, h, R, z, W, w) > 0 and F >= R * l and f >= z * r
    score = min(
        (H * E + K) / W,
        (h * G + k) / w,
        ((H * G + K) * z + (h * E + k) * R) / (W * z + w * R),
    )
    assert score >= Fr(1, den), (name, left, right, degree, den, float(score))
    return (
        f"namespace {name}\n\n"
        + leanRow(lo, "left")
        + leanRow(hi, "right")
        + f"""theorem band {{g : ℝ}} (h : {left}/1000 ≤ g) (hh : g ≤ {right}/1000)
    {{ω : State}} (hω : Bulk g ω) : 1/{den} ≤ bragg ω := by
  refine Sweep.interval left_holds right_holds Sweep.verified{a} ?_ h hh hω
  norm_num [Line.Covers,Line.Fits,Line.slack,left,right,Row.line,Row.weight,Row.cross,val,unit]

end {name}

"""
    )


families = {
    "Core": [
        [415, 440, 28, 1000],
        [440, 480, 18, 1000],
        [480, 650, 14, 1000],
        [650, 880, 14, 1000],
        [880, 1090, 14, 1000],
        [1090, 1170, 16, 1000],
        [1170, 1200, 16, 1000],
        [1200, 1215, 23, 1000],
        [1215, 1220, 30, 1000],
    ],
    "West": [
        [368, 370, 40, 20000],
        [370, 385, 26, 20000],
        [385, 400, 28, 2500],
        [400, 415, 22, 2500],
    ],
    "East": [
        [1220, 1250, 20, 2500],
        [1250, 1260, 24, 2500],
        [1260, 1280, 25, 20000],
        [1280, 1285, 30, 20000],
        [1285, 1288, 36, 20000],
    ],
}
head = "module\n\npublic import Bilayer.Cert.Mixed\npublic import Bilayer.Sweep.Trial\npublic import Bilayer.Sweep.Values\n\n@[expose] public section\nnoncomputable section\nopen Classical Finset Filter Topology\nopen scoped Matrix ComplexConjugate\n\nnamespace Bilayer.Cert\nopen Bilayer.Order\n\n/- Generated by scripts/order.py. All inequalities are checked by the Lean kernel. -/\nset_option maxRecDepth 8000\nset_option maxHeartbeats 12000000\n\n"


def generate(name, write_file):
    p = Path("Bilayer/Cert/Blocks") / (name + ".lean")
    text = head
    for l, r, n, den in families[name]:
        print(f"{p}  {l}/1000 ... {r}/1000, target 1/{den}, degree {n}", flush=True)
        text += block(f"B{l}", l, r, n, den)
    text += "end Bilayer.Cert\n"
    if write_file:
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")
    else:
        if p.read_text(encoding="utf-8") != text:
            raise ValueError(
                f"candidate differs from {p}; a different LP optimum may still be valid"
            )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("names", nargs="*")
    parser.add_argument(
        "--write", action="store_true", help="replace generated source files"
    )
    args = parser.parse_args()
    for name in args.names or families:
        generate(name, args.write)
