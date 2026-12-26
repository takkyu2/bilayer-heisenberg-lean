"""Search a period-two bilayer strip with two independent auxiliary boundaries.

Floating point discovery. All operators use Pauli units until the energy is
divided by 4. Even and odd columns lie in opposite layers. Only their rung has weight g.
R=3 is exploratory. Only R=2 has a transfer verifier.
Adapted from the variational strip bath search used in takkyu2/honeycomb-neel-lean. Discovery only.
"""

import time
from scripts import ladder_grad as z
import numpy as np
import scipy.linalg as la
import argparse


def act(x, r, k):
    d, n, e = x.shape
    a = x.reshape(d, 2**r, 2, -1)
    b = np.empty_like(a)
    b[:, :, 0] = a[:, :, 1 if k else 0] * (-1 if k == 2 else 1)
    b[:, :, 1] = a[:, :, 0 if k else 1] * (1 if k else -1)
    return b.reshape(x.shape)


def bath_opt(p, F, jit=1.0e-13):
    d, u = la.eigh(z.sym(p))
    assert d[0] >= -1.0e-11 and 0.8 < np.sum(d) < 1 + 1.0e-8
    d = np.maximum(d, jit)
    q0 = np.sqrt(d)
    Q = [u @ ((u.T @ v @ u) / (q0[:, None] * q0[None, :])) @ u.T for c, v in F]
    assert max(la.norm(v, 2) for v in Q) < 1.003
    h = (u * q0) @ u.T
    g = sum(c * t @ h @ t.T for (c, v), t in zip(F, Q))
    K = u @ ((u.T @ g @ u) / (q0[:, None] + q0[None, :])) @ u.T
    return Q, K


def advance(p, t, r, v=None):
    # p is a batch of (left bond, left bond') densities. t is
    # (left bond, open index r, physical trace, right bond).
    n, d, _ = p.x.shape
    if v is None:
        v = t
    A = (
        (p.transpose(0, 2, 1) @ t.reshape(d, -1))
        .reshape(n, d, r, -1, d)
        .transpose(0, 2, 4, 1, 3)
        .reshape(n * r * d, -1)
    )
    B = v.transpose(0, 2, 1, 3).reshape(-1, r * d)
    return (A @ B).reshape(n, r, d, r, d).transpose(0, 1, 3, 2, 4).reshape(-1, d, d)


def exposed(t, w, r, side):
    d = len(t.x)
    X = t.reshape(d, 1 << w, r, r, d)
    return X.transpose(0, 2 + side, 1, 3 - side, 4).reshape(d, r, -1, d)


def neighbors(a, b, p, w, r, side, left, right):
    d = len(a.x)
    B = exposed(b, w, r, side)
    A = exposed(a, w, r, side) if left or right else None
    L = p.reshape(1, d, d)
    R = z.T(a.t, np.eye(d)[None, :, :])
    for i in range(left, 0, -1):
        L = advance(L, A if i % 2 else B, r)
    for i in range(right, 0, -1):
        R = advance(R, (A if i % 2 else B).transpose(3, 1, 2, 0), r)
    return L, R, B


def boundary(a, b, p, w, r, side, left, right):
    d = len(a.x)
    L, R, B = neighbors(a, b, p, w, r, side, left, right)

    def axes(X, h):
        if h < 2:
            return X
        p = tuple(range(0, 2 * h, 2)) + tuple(range(1, 2 * h, 2)) + (2 * h, 2 * h + 1)
        return X.reshape(*([r] * (2 * h)), d, d).transpose(*p).reshape(-1, d, d)

    L, R = axes(L, left), axes(R, right)
    dims = (r**left, r, r**right)
    u = (0, 2, 4, 1, 3, 5)
    hdim = int(np.prod(dims))
    # Resolve the measured physical bit once. The interchanged legs
    # give the transpose because the two input densities are symmetric.
    n = len(L.x)
    k = 0 if side == 0 else w - 1

    def half(j):
        def select(Y):
            return Y.reshape(d, r, 2**k, 2, -1, d)[:, :, :, j].reshape(d, r, -1, d)

        def adj(Y):
            Z = np.zeros_like(B.x)
            Z.reshape(d, r, 2**k, 2, -1, d)[:, :, :, j] = Y.reshape(d, r, 2**k, -1, d)
            return Z

        return B.transform(select, adj)

    sub = [half(j) for j in range(2)]

    def prefix(Y):
        return (
            (L.transpose(0, 2, 1).reshape(n * d, d) @ Y.reshape(d, -1))
            .reshape(n, d, r, -1, d)
            .transpose(0, 2, 4, 1, 3)
            .reshape(n * r * d, -1)
        )

    def join(X, Y):
        v = (
            (X @ Y.transpose(0, 2, 1, 3).reshape(-1, r * d))
            .reshape(n, r, d, r, d)
            .transpose(0, 1, 3, 2, 4)
            .reshape(-1, d, d)
        )
        m = v.reshape(-1, d * d) @ z.tr(R.reshape(-1, d * d))
        return m.reshape(*np.repeat(dims, 2)).transpose(*u).reshape(hdim, hdim)

    def lin(X, Y, c):
        out = z.T(X.t, X.x + c * Y.x)
        X.t(lambda: (X.give(out.g), Y.give(c * out.g)))
        return out

    P, T = map(prefix, sub)
    A = join(P, sub[0])
    C = join(T, sub[1])
    M = join(P, sub[1])
    U = z.tr(M)
    state = lin(A, C, 1)
    H = [lin(A, C, -1), lin(M, U, 1), lin(U, M, -1)]
    F = [
        (c, (Y.x + (1 if j != 2 else -1) * Y.x.T) * 0.5)
        for j, (c, Y) in enumerate(zip((1.0, 1.0, 1.0), H))
    ]
    Q, K = bath_opt(state.x, F)
    v = -np.sum(K * state.x)
    state.give(-K)
    for i, (c, f) in enumerate(F):
        v += c * np.sum(Q[i] * f)
        H[i].give(c * Q[i])
    return v, (state.x, Q, K)


def data(t, p, w, r, g, left=0, right=0):
    d = len(t[0])
    tape = z.Tape()
    a, b = [z.T(tape, x) for x in t]
    P = [z.T(tape, x) for x in p]
    ws = [(h @ x.reshape(d, -1)).reshape(x.x.shape) for h, x in zip(P, (a, b))]
    val = 0.0

    def site(x, i, k):
        return x.transform(
            lambda y: act(y, i, k), lambda h: act(h, i, k) * (1 if k != 2 else -1)
        )

    for j, (x, u) in enumerate(zip((a, b), ws)):
        y = (a, b)[1 - j]
        for i in range(w):
            for k, c in enumerate((1.0, 1.0, 1.0)):
                X = site(x, i, k)
                if i + 1 < w:
                    Z = site(X, i + 1, k)
                    val += c * np.sum(Z.x * u.x)
                    Z.give(c * u.x)
                    u.give(c * Z.x)
                L = z.tr(u.reshape(-1, d)) @ X.reshape(-1, d)
                if j == 0:
                    R = y.reshape(d, -1) @ z.tr(site(y, i, k).reshape(d, -1))
                    val += g * np.sum(L.x * R.x)
                    L.give(g * R.x)
                    R.give(g * L.x)
                A = z.tr(y.reshape(-1, d)) @ (L @ y.reshape(d, -1)).reshape(-1, d)
                B = x.reshape(d, -1) @ z.tr(X.reshape(d, -1))
                val += np.sum(A.x * B.x)
                A.give(B.x)
                B.give(A.x)
    # Release each boundary graph before building the next one.
    tape.reverse()
    env = []

    for j in (0, 1):
        for i in (0, 1):
            value, Y = boundary(
                (a, b)[1 - j], (a, b)[j], P[(j - left) % 2], w, r, i, left, right
            )
            val += value
            env.append(Y)
            tape.reverse()
    return val, [a.g, b.g], [x.g for x in P], env


def initialize(w, r, d, rng, src=None):
    sizes = [(1 << w) * r * r] * 2
    l = []
    for i, f in enumerate(sizes):
        A = rng.normal(size=(d, f, d)) * (0.6 / np.sqrt(f * d))
        A[0, 0, 0] = 3.0
        if src is not None:
            V = src["ab"[i]]
            g, fd, _ = V.shape
            assert g <= d
            A[:g] *= 0.003
            if g == d and fd == f:
                l.append(V.copy())
                continue
            if fd != f:
                s = int(src["R"])
                assert r >= s and fd == (1 << w) * s * s
                A[:g, :, :g].reshape(g, 1 << w, r, r, g)[:, :, :s, :s, :] = V.reshape(
                    g, 1 << w, s, s, g
                )
            else:
                A[:g, :fd, :g] = V
        x = A.reshape(d, -1)
        u, h = la.qr(x.T, mode="economic")
        l.append((np.sign(h.diagonal())[:, None] * u.T).reshape(A.shape))
    return l


def run(args):
    r, w, d = args.R, args.width, args.D
    rng = np.random.default_rng(args.seed)
    if (
        w not in (1, 2, 3, 4)
        or r not in (2, 3)
        or not 1 <= d <= 64
        or not 0 <= args.left == args.right <= 2
    ):
        raise ValueError("Use w=1,2,3,4, R=2,3, 1<=D<=64 and equal left/right radii 0,1,2")
    t = initialize(w, r, d, rng, np.load(args.src) if args.src else None)
    p = z.density(t, np.eye(d) / d)
    step = args.rate
    start = time.monotonic()
    best = -1.0e8
    aux = None
    for k in range(args.n):
        f, da, dp, env = data(t, p, w, r, args.g, args.left, args.right)
        G, aux = z.grad(t, p, da, dp, aux)
        if (k == 0 or k == 24) and args.check:
            D = [rng.normal(size=x.shape) / d for x in t]
            for x, h in zip(t, D):
                g = h.reshape(d, -1)
                g -= g @ x.reshape(d, -1).T @ x.reshape(d, -1)
            dx = 3.0e-6 if w == 4 else 4.0e-7

            def val(s):
                v = z.step(t, D, s)
                return data(v, z.density(v, p[0]), w, r, args.g, args.left, args.right)[
                    0
                ]

            diff = (val(dx) - val(-dx)) / (2 * dx)
            print("gradient", diff, z.dot(G, D), diff - z.dot(G, D), flush=True)
            assert abs(diff - z.dot(G, D)) < 2.0e-6
        h = [
            la.solve(
                x + np.eye(d) * args.reg, y.reshape(d, -1), assume_a="pos"
            ).reshape(y.shape)
            for x, y in zip(p, G)
        ]
        nv = z.dot(G, h)
        ok = f > best
        if ok:
            if k:
                v = (f - best) / (step * pred)
                step = min(
                    0.18,
                    step
                    * (
                        1.25
                        if v > 0.65
                        else 1.08 if v > 0.5 else 0.80 if v < 0.3 else 1.0
                    ),
                )
            best = f
            prev = t
            old = p
            pred = nv
            dh = h
            if args.dest and (k % args.save == 0 or k == args.n - 1):
                saved = dict(
                    a=t[0],
                    b=t[1],
                    rho0=p[0],
                    rho1=p[1],
                    R=r,
                    width=w,
                    coupling=args.g,
                    left=args.left,
                    right=args.right,
                )
                for i, (u, Q, K) in enumerate(env):
                    saved.update({f"p{i}": u, f"Q{i}": np.stack(Q), f"K{i}": K})
                np.savez(args.dest, **saved)
        else:
            step *= 0.45
        if k < 4 or k % args.log == 0 or k == args.n - 1:
            print(
                k,
                round(time.monotonic() - start, 2),
                "B",
                round(best / (8 * w), 12),
                "grad",
                round(nv, 10),
                "rate",
                round(step, 6),
                "aux",
                np.round(la.eigvalsh(env[0][0])[[0, -1]], 10),
                flush=True,
            )
        if nv < 1.0e-17 or step < 1.0e-12:
            break
        t = z.step(prev, dh, step)
        p = z.density(t, old[0])


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("width", type=int)
    p.add_argument("R", type=int)
    p.add_argument("D", type=int)
    p.add_argument("--left", type=int, default=0)
    p.add_argument("--right", type=int, default=0)
    p.add_argument("--g", type=float, default=1.0)
    p.add_argument("--dest")
    p.add_argument("--src")
    p.add_argument("--n", type=int, default=450)
    p.add_argument("--log", type=int, default=10)
    p.add_argument("--save", type=int, default=25)
    p.add_argument("--seed", type=int, default=37)
    p.add_argument("--rate", type=float, default=0.03)
    p.add_argument("--reg", type=float, default=1.0e-8)
    p.add_argument("--check", action="store_true")
    run(p.parse_args())
