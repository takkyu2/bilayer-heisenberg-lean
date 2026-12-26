"""Integer witnesses for the centred vector Gram matrix.

The point group is used only to find small factors.  Lean expands their
columns in real space, with no hypothesis on ranks or group orbits.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations

import numpy as np
import scipy.sparse as sp

from scripts import dual as dl, family, moments as m
from scripts.family import add, addr, dot, f, mix, scale, sub


def features(r, depth, width=2):
    def region(k):
        return [
            (x, y, z)
            for x in range(-k, k + 1)
            for y in range(-k, k + 1)
            if abs(x) + abs(y) <= k
            for z in range(2)
        ]

    for i in region(r):
        yield (i,)
    for i, j in combinations(region(r), 2):
        if m.dist(i, j) <= width:
            yield i, j
    for t in combinations(region(depth), 3):
        if m.root in t and sum(m.dist(a, b) == 1 for a, b in combinations(t, 2)) >= 2:
            for a in t:
                b, c = (i for i in t if i != a)
                yield a, b, c


def number(t):
    return 3 * len(t)


def turn(t, k):
    def reflect(x, y, z):
        if k & 1:
            x = -x
        if k & 2:
            y = -y
        return (y, x, z) if k & 4 else (x, y, z)

    v = tuple(reflect(*p) for p in t)
    if len(v) > 1 and v[-1] < v[-2]:
        return v[:-2] + (v[-1], v[-2]), (-1 if len(v) == 2 else 1)
    return v, 1


def bases(ops):
    index = {q: i for i, q in enumerate(ops)}
    for h in (0, 1, 3):
        for sign in (1, -1) if h != 1 else (0,):
            used = set()
            vectors = []
            for i, t in enumerate(ops):
                if i in used:
                    continue
                col = defaultdict(int)
                for k in range(8 if sign else 4):
                    u, a = turn(t, k)
                    col[index[u]] += (
                        a * (-1) ** ((k & h).bit_count()) * (sign if k & 4 else 1)
                    )
                used.update(col)
                if col[i]:
                    assert all(abs(v) == col[i] for v in col.values())
                    vectors.append([(j, v // col[i]) for j, v in col.items()])
            if vectors:
                yield vectors


def overlap(i, j, r):
    return scale(-2 if i == r else 2 if j == r else 0, dot(i, j))


def currents(i, j, a, b):
    t = sub({0: 6}, scale(2, dot(i, j)))
    if (i, j) == (a, b):
        return t
    if (i, j) == (b, a):
        return scale(-1, t)
    return sub(f(i, a, j, b), f(i, b, j, a))


def first(j, b, i, c, d):
    if i == c or i == d:
        e = d if i == c else c
        return sub(
            add(dot(b, e), currents(j, b, i, e)),
            add(overlap(i, e, b), overlap(j, b, e)),
        )
    return sub(f(b, i, c, d), mix(j, b, i, c, d))


def joined(i, a, b, j, c, d):
    if i == j:
        return scale(3, f(a, b, c, d))
    if j == a:
        return first(j, b, i, c, d)
    if j == b:
        return first(j, a, i, c, d)
    if i == c:
        return first(i, d, j, a, b)
    if i == d:
        return first(i, c, j, a, b)
    if a not in (c, d):
        a, b = b, a
    if a == d:
        c, d = d, c
    assert a == c
    return (
        sub(scale(3, dot(i, j)), scale(2, f(i, j, a, b))) if b == d else f(i, j, b, d)
    )


@lru_cache(None)
def entry(t, u):
    if len(t) > len(u):
        return entry(u, t)
    if len(t) == 1:
        if len(u) == 1:
            return dot(*t, *u)
        if len(u) == 2:
            return overlap(*u, *t)
        return f(*t, *u)
    if len(t) == 2:
        return currents(*t, *u) if len(u) == 2 else mix(*t, *u)
    return joined(*t, *u)


def matrix(ops, group, p, ix):
    n = len(group)
    gram = np.zeros((n, len(ops)))
    for h, row in enumerate(group):
        norm = (len(row) * number(ops[row[0][0]])) ** -0.5
        for j, a in row:
            gram[h, j] = a * norm
    I, J, V = [], [], []
    for e, (i, j) in enumerate(zip(*np.tril_indices(n))):
        k = group[i][0][0]
        assert group[i][0][1] == 1
        factor = gram[i, k] * len(group[i]) * np.sqrt(1 + (int(i) != int(j)))
        for r, _ in group[j]:
            for key, num in entry(ops[k], ops[r]).items():
                I.append(e)
                J.append(ix(key))
                V.append(num * factor * gram[j, r])
    coeff = sp.coo_matrix((V, (I, J)), shape=(n * (n + 1) // 2, p.m)).tocsr()
    return gram, coeff


def decode(dual, n):
    M = np.zeros((n, n))
    i, j = np.tril_indices(n)
    M[i, j] = dual / np.where(i == j, 1, np.sqrt(2))
    M[j, i] = M[i, j]
    return M


class Patch(family.Patch):
    def __init__(self, full, shape):
        super().__init__(full)
        self.shape = tuple(shape)
        self.ops = list(features(*shape))
        self.groups = []

    def further(self, g, p, ix, ids):
        for i, group in enumerate(bases(self.ops)):
            W, H = matrix(self.ops, group, p, ix)
            p.add(H, "psd", ("triad", i))
            self.groups.append((W, H))
        self.keys = {v: k for k, v in ids.items()}
        super().further(g, p, ix, ids)

    def subtract(self, p, local):
        super().subtract(p, local)
        for i, (W, H) in enumerate(self.groups):
            for key, v in enumerate(H.T @ p.y["triad", i]):
                if v:
                    local[self.keys[key]] -= v

    def finish(self, p, A):
        super().finish(p, A)
        parts = []
        for i, (W, H) in enumerate(self.groups):
            eigen, M = np.linalg.eigh(decode(p.y["triad", i], len(W)))
            active = eigen > 1e-10
            part = (W.T @ M[:, active]) * np.sqrt(dl.R * eigen[active])
            parts.append(part)
        vals = np.rint(np.hstack(parts)).astype(np.int64)
        vals = vals[:, (vals != 0).any(axis=0)]
        C = vals @ vals.T
        G = defaultdict(int)
        for i, t in enumerate(self.ops):
            for j, u in enumerate(self.ops[: i + 1]):
                s = int(C[i, j]) * (1 + (i != j))
                if not s:
                    continue
                for key, num in entry(t, u).items():
                    G[key, 0] += s * num
        A.triad = G
        A.total = defaultdict(int, A.adjusted)
        for key, c in G.items():
            A.L[key] -= 24 * c
            A.total[key] += c
        A.triad_ops = self.ops
        A.triad_values = vals
        A.triad_shape = self.shape
        print("Gram", vals.shape, "observables", len(G), flush=True)


def literal(t):
    return ("", ".one ", ".two ", ".three ")[len(t)] + " ".join(addr(i) for i in t)


def factor(ops, values, *, pairs=1400):
    # Blanking an entire feature does not require a column in Lean.
    used = (values != 0).any(axis=1)
    values = values[used]
    ops = [f for f, yes in zip(ops, used) if yes]
    w = 1 + int(abs(values).max()).bit_length()
    k = values.shape[1]
    b = 2 * w + k.bit_length() + 1
    if k * max(abs(int(x)) for x in values.ravel()) ** 2 >= 2**63:
        raise ArithmeticError("dot product too large for signed 64-bit arithmetic")
    C = values @ values.T
    n = len(ops)
    cur = 0
    parts = []
    ans = defaultdict(int)
    while cur < n:
        budget = max(pairs, n - cur)
        first = cur
        rows = []
        block = defaultdict(int)
        while cur < n and budget >= n - cur:
            i = cur
            budget -= n - i
            vs = values[i]
            x = sum((int(v) + (1 << (w - 1))) << (w * h) for h, v in enumerate(vs))
            rows.append(f"({literal(ops[i])},{x})")
            for j in range(i, n):
                a = int(C[i, j]) * (1 + (j != i))
                if a:
                    for key, num in entry(ops[i], ops[j]).items():
                        block[key, 0] += num * a
            cur += 1
        assert first < cur
        for key, x in block.items():
            ans[key] += x
        parts.append((",\n    ".join(rows), dl.litLin(block)))
    items = []
    nxt = "[]"
    for j in reversed(range(len(parts))):
        vec, bill = parts[j]
        items.append(
            f"""def cols{j} : Dynamic.Triad.Columns :=
  [{vec}]

def span{j} : Dynamic.Triad.Columns := cols{j} ++ {nxt}

def gram{j} : Lin :=
  {bill}

theorem part{j} : Dynamic.Triad.summarize
    (Dynamic.Triad.portion {w} {k} {b} {nxt} cols{j}) = gram{j} :=
  eq_of_beq (by decide +kernel)

"""
        )
        nxt = f"span{j}"
    fees = "[]"
    for j in reversed(range(len(parts))):
        fees = f"(gram{j} ++ {fees})"
    payment = "payment : Lin := " + fees
    final = "grouped"
    ref = "payment"
    if len(parts) > 20:
        fees = ",".join(f"gram{j}" for j in range(len(parts)))
        payment = f"payment : List Lin := [{fees}]"
        final = "joined_blocks (s:=payment)"
        ref = "payment.flatten"
    proof = "\n".join(
        f"  refine Dynamic.Triad.Checked.cons cols{j} part{j} ?_"
        for j in range(len(parts))
    )
    return (
        "".join(items)
        + f"""def {payment}

theorem portions : Dynamic.Triad.Checked {w} {k} {b} span0 {ref} := by
{proof}
  exact .nil

def matrixSum : Lin :=
  {dl.litLin(ans)}

theorem matrix_ok : Dynamic.Flips.Valid matrixSum := by
  refine Dynamic.Triad.{final} (w:={w}) (k:={k}) (b:={b}) ?_ ?_ portions ?_
  · decide +kernel
  · decide +kernel
  exact eq_of_beq (by decide +kernel)

"""
    )


def extend(A, text):
    s = family.extend(A, text)
    part = (
        factor(A.triad_ops, A.triad_values)
        + f"""def combinedBill : Lin :=
  {dl.litLin(A.total)}

theorem combined_eq : Lin.compact (paidWithStation ++ matrixSum) = combinedBill := by
  exact eq_of_beq (by decide +kernel)

"""
    )
    assert "kinetic paidWithStation budget" in s
    return (
        s.replace("set_option maxRecDepth 60000", "set_option maxRecDepth 800000")
        .replace(
            "set_option maxHeartbeats 240000000",
            "set_option maxHeartbeats 0\nset_option Elab.async false",
        )
        .replace(
            "public import Bilayer.Station.Family",
            "public import Bilayer.Triad.Merge"
            if "joined_blocks" in part
            else "public import Bilayer.Triad.Portion",
        )
        .replace("def remainder :", part + "def remainder :")
        .replace("kinetic paidWithStation budget", "kinetic combinedBill budget")
        .replace("budget kinetic paidWithStation", "budget kinetic combinedBill")
        .replace(
            "  refine Station.add_family",
            "  refine Dynamic.Triad.add_compressed ?_ matrix_ok combined_eq\n  refine Station.add_family",
        )
    )
