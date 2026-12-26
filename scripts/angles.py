"""Propose rational settings for the Lean variational bound via a Pauli path walk."""

from pathlib import Path
import re
from functools import lru_cache
from collections import Counter
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import minimize


@lru_cache(None)
def trig(rung):
    source = Path("Bilayer/Sweep/Tables.lean").read_text()

    def array(part):
        chunk = (
            source.split("def " + part + " :")[1]
            .split("def ")[0]
            .split("| " + ("true" if rung else "false") + " => [")[1]
            .split("]")[0]
        )
        return [
            tuple(map(int, w)) for w in re.findall(r"⟨(\d+),(\d+),(\d+),(\d+)⟩", chunk)
        ]

    ops = array("outer") + array("inner")
    cnt = Counter()
    a = [0] * 8

    def walk(h, x, y, sign):
        if h == len(ops):
            if y == 0:
                cnt[tuple(a)] += sign
            return
        i, j, key, active = ops[h]
        if y & active != y:
            return
        b = y >> i & 1
        if ((x >> i) ^ (x >> j) ^ b) & 1:
            a[key] += 1
            walk(h + 1, x, y, sign)
            a[key] -= 1
            a[key + 4] += 1
            walk(h + 1, x ^ (1 << i), y ^ (1 << i) ^ (1 << j), (-1 if b else 1) * sign)
            a[key + 4] -= 1
        else:
            walk(h + 1, x, y, sign)

    walk(0, 3, 0, 1)
    walk(0, 0, 3, -1)
    walk(0, 3, 3, -1)
    return np.array([(*t, q) for t, q in cnt.items() if q], np.int64)


def trial(t):
    t = np.array(t)
    a = np.r_[(1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)]

    def val(m):
        return np.sum(np.prod(a[None, :] ** m[:, :-1], axis=1) * m[:, -1])

    return val(trig(False)) / 2, val(trig(True)) / 8


def exact(t):
    u = [Q(int(i), 10000) for i in t]
    a = [(1 - i * i) / (1 + i * i) for i in u] + [2 * i / (1 + i * i) for i in u]

    def val(m):
        return sum(int(x[-1]) * np.prod([v ** int(j) for v, j in zip(a, x)]) for x in m)

    return int(100000000 * val(trig(False)) / 2), int(100000000 * val(trig(True)) / 8)


@lru_cache(None)
def opt(g):
    def cost(t):
        a, b = trial(t)
        return -a - g * b

    z = minimize(cost, [0.095, 0.09 * g, 0.04, 0.04 * g], tol=1e-10).x
    t = np.rint(1e4 * z).astype(int).clip(min=0)
    a, b = exact(t)
    return a, b, list(map(int, t))


def upper_trial(g):
    a, b, t = opt(g)
    return (a + g * b) / 1e8


def refined():
    print(
        Path("Bilayer/Sweep/Values.lean")
        .read_text()
        .split("def setting380")[0]
        .rstrip()
    )
    for j in [0, 100, 190, 225, 280, 335, 1350, 1410, 1470, 1510, 1550, 1610]:
        a, b, t = opt(j / 1000)
        print(
            f"""
def setting{j} : ℕ → ℕ
  | 0 => {t[0]}
  | 1 => {t[1]}
  | 2 => {t[2]}
  | _ => {t[3]}

theorem verified{j} : Verified setting{j} {a} {b} := by
  unfold Verified Charge
  constructor <;> decide +kernel"""
        )
    print("\nend Bilayer.Sweep")


if __name__ == "__main__":
    refined()
