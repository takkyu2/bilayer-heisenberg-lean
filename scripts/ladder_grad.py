"""Differentiation and stationary distributions for the optional strip search.

Adapted from the relaxation search used in takkyu2/honeycomb-neel-lean.
"""

import numpy as np
from scipy.linalg import eigh


class Tape(list):
    def __call__(self, f):
        self.append(f)

    def reverse(self):
        while self:
            self.pop()()


class T:
    def __init__(self, tape, x):
        self.t = tape
        self.x = x
        self.g = None

    def give(self, g):
        if self.g is None:
            self.g = g
        else:
            self.g = self.g + g

    def transform(self, f, adj):
        z = T(self.t, f(self.x))
        self.t(lambda: self.give(adj(z.g)))
        return z

    def reshape(self, *shape):
        return self.transform(
            lambda x: x.reshape(*shape), lambda u: u.reshape(self.x.shape)
        )

    def transpose(self, *perm):
        return self.transform(
            lambda x: x.transpose(*perm), lambda u: u.transpose(*np.argsort(perm))
        )

    def __matmul__(self, y):
        assert isinstance(y, T) and self.t is y.t
        z = T(self.t, self.x @ y.x)

        def back():
            self.give(z.g @ y.x.swapaxes(-1, -2))
            u = self.x.swapaxes(-1, -2) @ z.g
            while u.ndim > y.x.ndim:
                u = u.sum(axis=0)
            y.give(u)

        self.t(back)
        return z


def tr(x):
    return x.transpose(1, 0)


def sym(x):
    return (x + x.T) / 2


def right(t, v):
    d = len(t)
    return (t @ v).reshape(d, -1) @ t.reshape(d, -1).T


def left(t, v):
    d = len(t)
    z = t.reshape(-1, d)
    return z.T @ (v @ t.reshape(d, -1)).reshape(-1, d)


def loop(t, step, w, eps=5.0e-12):
    n = 0.0
    x = w
    for i in range(320):
        y = step(t, x)
        n = np.max(abs(y - x))
        if n < eps:
            return y
        x = y
    raise ValueError(n)


def density(t, p):
    def evolve(t, x):
        q = sym(left(t[1], left(t[0], x)))
        return q / np.trace(q)

    u = loop(t, evolve, p, 1.0e-14)
    return [u, sym(left(t[0], u))]


def grad(t, p, dA, dR, z=None):
    d = len(t[0])
    r = [sym(v) - np.eye(d) * np.sum(v * x) for x, v in zip(p, dR)]

    def once(j, x):
        h = r[j] + sym(right(t[j], x))
        return h - np.eye(d) * np.sum(h * p[j])

    w = loop(t, lambda t, x: once(0, once(1, x)), np.zeros((d, d)) if z is None else z)
    v = [w, once(1, w)]
    g = []
    for j in (0, 1):
        a = t[j].reshape(d, -1)
        f = dA[j].reshape(d, -1) + 2 * p[j] @ (t[j] @ v[1 - j]).reshape(d, -1)
        f -= f @ a.T @ a
        g.append(f.reshape(t[j].shape))
    return g, w


def dot(x, y):
    return sum(np.sum(a * b) for a, b in zip(x, y))


def step(t, g, step):
    x = []
    for a, d in zip(t, g):
        v = a.reshape(len(a), -1) + step * d.reshape(len(a), -1)
        p, b = eigh(v @ v.T)
        x.append(((b / np.sqrt(p)) @ (b.T @ v)).reshape(a.shape))
    return x
