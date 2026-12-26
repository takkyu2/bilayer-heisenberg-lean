"""Discovery only. Round an exploratory strip to an integer certificate."""

import sys
from pathlib import Path

import numpy as np


def pack(path, dest):
    with np.load(path, allow_pickle=False) as s:
        z = dict(s)
    w, r, left, right = (int(z[k]) for k in ("width", "R", "left", "right"))
    if r != 2 or left != right or not 0 <= left <= 2:
        raise ValueError("Requires R=2 and equal radii <=2.")
    keep = 2 ** (left + right + 1)
    out = dict(shape=np.array([w, r, left, right], np.int64))
    basis = []
    for i in range(2):
        val, v = np.linalg.eigh(z[f"rho{i}"])
        basis.append(v)
        p = np.maximum(1, np.rint(val * 2**60).astype(np.int64))
        p[-1] += 2**60 - sum(map(int, p))
        out[f"p{i}"] = p
    for i, name in enumerate("ab"):
        a = z[name]
        t = (basis[i].T @ a.reshape(len(a), -1)).reshape(a.shape) @ basis[1 - i]
        out[name] = np.rint(t * 2**50).astype(np.int64)
    for j in range(4):
        p, v = np.linalg.eigh(z[f"p{j}"])
        if len(p) != keep or p[0] <= 1e-15:
            raise ValueError(
                "Singular boundary. Refine the trial or reduce its radius."
            )
        m = keep
        v = v[:, -m:]
        out[f"u{j}"] = np.rint(v * (1 - 1e-10) * 2**50).astype(np.int64)
        out[f"w{j}"] = np.rint(np.sqrt(p[-m:]) * 2**50).astype(np.int64)
        q = np.rint((v.T @ z[f"Q{j}"] @ v) * 2**50).astype(np.int64)
        q = (
            np.tril(q)
            + np.tril(q, -1).transpose(0, 2, 1) * np.array([1, 1, -1])[:, None, None]
        )
        np.fill_diagonal(q[2], 0)
        out[f"q{j}"] = q
        print("kept", m, "of", len(p), "tail", p[:-m].sum())
    np.savez_compressed(dest, **out)
    print(dest, Path(dest).stat().st_size)


if __name__ == "__main__":
    pack(sys.argv[1], sys.argv[2])
