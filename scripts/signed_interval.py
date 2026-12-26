"""Compare endpoint certificates and cuts before proving them in Lean.

The PRNG and numerical solver play no part here. These integer diagnostics
do not replace Oriented.fitsSector, which starts at the checked Lean knots.
"""
import argparse
from ast import literal_eval
from collections import defaultdict
from functools import lru_cache
from math import comb, isqrt
from pathlib import Path
import re
from types import SimpleNamespace

from scripts.dual import adjust, bern
from scripts.credit import gains
from scripts.taper import prices


def read(path):
    text = path.read_text()
    m = re.search(r"def witness : Knot := ⟨(\d+),(\d+),(\d+),(-?\d+),(-?\d+),", text)
    ref, k, h, base, extra = map(int, m.groups())
    terms = literal_eval(re.search(r"def remainder : Lin :=\s*(\[[^\]]*\])", text)[1])
    row = defaultdict(int)
    for i,j,c in terms:
        row[i,j] += c
    return SimpleNamespace(ref=ref, K=k, H=h, cost=base, extra=extra, L=row)


def modify(a, left, b, right, degree):
    j = a.ref
    t = 24*gains(left, degree)[5]
    assert t >= 0
    a.L[0,0] -= 2*t*j*j
    a.L[0,1] += 3000*t*j
    a.L[0,2] -= 1000000*t
    _,_,_,u,v,_ = prices(right, degree)
    new = 12000*(u+v)
    b.cost += b.extra-new
    b.extra = new


def unpair(i):
    k = isqrt(i)
    d = i - k*k
    return (d,k) if d < k else (k,d-k)


def near(k):
    return max(unpair(k//2)) <= 12


@lru_cache(None)
def bounds(k):
    if k%2:
        t = k//2
        if t%2:
            return -3,0
        return 0, 1 if t and near(t) else 3
    x,z = unpair(k//2 - 1)
    y,w = unpair(z)
    return (-3 if len({0,x,y,w}) == 4 and all(map(near,(x,y,w))) else -9), 9


def net(row, signed):
    if not signed:
        return row[0] - sum(abs(v)*(3 if k%2 else 9) for k,v in row.items() if k)
    return row[0] + sum(v*bounds(k)[int(v<0)] for k,v in row.items() if k)


def controls(a, b, trial, value):
    l,r = a.ref,b.ref
    e,t = trial
    x = adjust(a,e,t,value,l,r,False)
    y = adjust(b,e,t,value,l,r,True)
    out = []
    for j in range(6):
        row = bern(x,l,r,j,4)
        for k,v in bern(y,l,r,j-1,4).items():
            row[k] += v
        out.append(row)
    return out


def wedge(rows, p, q):
    for j in range(6):
        s = defaultdict(int)
        for i in range(j+1):
            u = comb(5-i,j-i)*p**i*q**(j-i)
            for k,v in rows[i].items():
                s[k] += v*u
        yield s


def inspect(left, right, trial, degree=0, sector=None, reverse=False):
    a,b = read(left),read(right)
    if degree:
        modify(a,left,b,right,degree)
    assert a.ref < b.ref
    if sector:
        p,q = sector
        if reverse:
            assert q > 0
            p,q = q,p
        assert p > 0 and q >= 0
    def evaluate(n):
        rows = controls(a,b,trial,n)
        if reverse:
            rows.reverse()
        return list(wedge(rows,p,q)) if sector else rows
    x,y = evaluate(0),evaluate(1)
    for signed in (False,True):
        values = [net(row,signed)//(row[0]-y[i][0]) for i,row in enumerate(x)]
        print("signed" if signed else "absolute", a.ref,b.ref,values,min(values))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("left",type=Path)
    ap.add_argument("right",type=Path)
    ap.add_argument("--trial", type=int, nargs=2, default=(52416435,23059368))
    ap.add_argument("--degree", type=int, default=0, help="positive for two angular corrections")
    ap.add_argument("--sector", type=int, nargs=2)
    ap.add_argument("--reverse", action="store_true")
    inspect(**vars(ap.parse_args()))


if __name__ == "__main__":
    main()
