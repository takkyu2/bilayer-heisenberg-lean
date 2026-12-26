"""Propose twelve-spin Lagrange multipliers for the angular moment test.

Numerical eigenspaces of the total spin Casimir reduce the search cost.
Only the complete integer matrices enter the independent Lean verification.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
import numpy as np

from scripts import dual as dl
from scripts.twelve import (
    atom, canon_word, colors, column, permute, representatives, sites, tag
)


@lru_cache(None)
def sectors(full, words):
    idx = {w: i for i, w in enumerate(words)}

    def pair(i, j):
        return idx[min(
            canon_word((permute(i, g), permute(j, g), 0, 0))
            for g in colors(full) if not g & 4
        )]

    pairs = [pair(i, j) for i, j in combinations(range(12), 2)]
    blocks = []
    for d in colors(full):
        B = np.stack([atom(full, d, w) for w in words]).astype(float)
        scale = np.sqrt(B[0].diagonal())
        A = B / (scale[:, None] * scale)
        H = sum(A[i] for i in pairs)
        eig, vectors = np.linalg.eigh(H)
        assert np.max(abs(eig - eig.round())) < 1e-8
        for value in np.unique(eig.round()):
            Z = vectors[:, abs(eig - value) < 1e-8]
            blocks.append(Z.T @ A @ Z)
    return blocks


class Patch:
    def __init__(self, full):
        self.full = full
        self.name = tag(full)
        self.words = tuple(representatives(full))
        self.terms = [dl.eqP(sites(full), w) for w in self.words]

    def insert(self, g, p, ix, ids=None):
        local = [{ix(a): x for a, x in col.items()} for col in self.terms]
        B = -p.blocks(sectors(self.full, self.words))
        for i, col in enumerate(local):
            for j, v in col.items():
                B[i, j] = v
        p.add(B, "eq", self.name)

    def subtract(self, p, local):
        for c, col in zip(p.y[self.name], self.terms):
            for key, val in col.items():
                local[key] -= c * val

    def finish(self, p, A, margin=5e-8):
        den = dl.R // (32 if self.full else 16)
        coeff = dl.integer_coeff(p.y[self.name], den, margin)
        add(self.full, self.words, A, coeff)


def add(full, words, A, coeff):
    A.factors = [square_root(full, words, coeff, d) for d in colors(full)]
    A.supplement = coeff
    A.shape_name = tag(full)
    A.Y = defaultdict(int, A.Y)
    for c, w in zip(coeff, words):
        for key, val in column(full, w).items():
            z = int(c) * val
            A.Y[key, 0] += z
            A.L[key, 0] -= 24 * z


def square_root(full, words, coeff, d):
    M = np.einsum("i,ijk->jk", coeff, np.stack([atom(full, d, w) for w in words]))
    return dl.factor_matrix(M)


def proof(A):
    name = A.shape_name
    buf = f"def sideC : List ℤ :=\n  {dl.ls(A.supplement)}\n\n"
    count = len(A.factors)
    for d, (s, e, rows) in enumerate(A.factors):
        data = ",\n    ".join(hex(x) for x in rows)
        buf += f"def fac{d} : Block.Twelve.Factor := ⟨{s},{e},\n   [{data}]⟩\n\n"
    buf += "def sideMap : ℕ → Block.Twelve.Factor\n"
    for i in range(count):
        buf += f"  | {i if i+1<count else '_'} => fac{i}\n"
    return buf + checks(name, count)


def checks(name, count):
    ns = "Block.Twelve." + name
    proofs = ",".join(f"valid{i}" for i in range(count))
    buf = "\nset_option Elab.async false\n"
    for i in range(count):
        buf += f"""
theorem valid{i} : Block.Twelve.test {ns}.map{i}.size
    (Block.Twelve.Route.cost (Block.Twelve.mix {ns}.masks sideC))
    (Block.Twelve.weightedImage {ns}.map{i}.size {ns}.full{i} sideC) fac{i} := by
  decide +kernel
"""
    return buf + f"""
theorem ready : {ns}.Ready sideC sideMap :=
  ⟨{proofs}⟩

"""


def extend(A, text):
    name = A.shape_name
    ns = "Block.Twelve." + name
    other = "plane" if "plane" in A.data else "star"
    src = f"Wide.paired {other}Deck armC {other}C"
    before = f"  exact Wide.positive_pair {other}Full armOK {other}OK"
    assert before in text and src in text
    text = text.replace(
        "public import Bilayer.Wide.Block",
        f"public import Bilayer.Wide.Block\npublic import Bilayer.Twelve.{name}Block",
    )
    text = text.replace("def patch :", proof(A) + "def patch :")
    text = text.replace(src, f"Lin.compact ({src} ++ Block.Twelve.linear {ns}.deck sideC)")
    return text.replace(
        before,
        "  intro n g u hn hu\n"
        "  rw [Lin.val_compact,Lin.val_append]\n"
        f"  exact add_nonneg (Wide.both_nonneg {other}Full armOK {other}OK hn hu)\n"
        f"    ({ns}.positive ready hn hu)",
    )
