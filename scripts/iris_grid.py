"""Generate products involving physical rungs. Geometry and integer identities
are checked by the Lean kernel. Adapted from the single-layer atlas and dot
generators in takkyu2/square-xxz-lean.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path
from graphlib import TopologicalSorter
from types import SimpleNamespace
import ast
import pickle
import numpy as np
from scripts.iris import SINGLE, parse

TMP=Path(".lake/tmp")
OUT=Path("Bilayer/Iris/Mix")
OUT.mkdir(parents=True,exist_ok=True)
RADIX=1<<128

PERMS = [
    (k, (-1) ** sum(a > b for j, a in enumerate(k) for b in k[j + 1 :]))
    for k in permutations((0, 1, 2))
]


def evaluate(lines, ports, ev, power):
    if power % 2:
        return
    if ev:
        l, r = ev[0], ev[1]
        for k, sgn in PERMS:
            yield from evaluate(
                lines + [(l[i], r[k[i]]) for i in range(3)], ports, ev[2:], power + 1 - sgn
            )
    else:
        # lines are colour equalities. Every free component has two ports.
        classes = {}

        def root(x):
            while x in classes:
                x = classes[x]
            return x

        for x, y in lines:
            a, b = root(x), root(y)
            if a != b:
                classes[b] = a
        group = defaultdict(list)
        allnodes = {u for line in lines for u in line}
        for x, i in ports:
            group[root(x)].append(i)
        assert all(len(w) == 2 for w in group.values())
        loops = len(allnodes) - len(classes) - len(group)
        assert loops >= 0
        yield tuple(sorted(tuple(sorted(w)) for w in group.values())), 3**loops * (1 - power % 4)


@lru_cache(250000)
def algebra(l, m, a, b, same):
    # O(a,u)^dagger O(b,v), vector indices summed.
    lines = []
    ev = []
    n = l + m
    for j, r, k in ((0, a, l), (l, b, m)):
        for t in range(j + r, j + k, 2):
            lines.append((t, t + 1))
        if r == 3:
            ev.append((j, j + 1, j + 2))
        if r == 1:
            lines.append((n, j))
        if r == 2:
            ev.append((n, j, j + 1))
    assert (a in (1, 2)) == (b in (1, 2))
    ids = [j for j in range(n) if all(j != i and j != k for i, k in same)]
    ports = [(i, i) for i in ids]
    terms = defaultdict(int)
    for mask in range(1 << len(same)):
        h = m % 2 - l % 2 + mask.bit_count()
        if h % 2:
            continue
        links = lines.copy()
        left = ports.copy()
        eps = ev.copy()
        for r, (i, k) in enumerate(same):
            if mask >> r & 1:
                eps.append((i, k, n + 1 + r))
                left.append((n + 1 + r, i))
            else:
                links.append((i, k))
        assert len(eps) % 2 == 0
        for p, c in evaluate(links, left, eps, h):
            terms[p] += c
    return [(tuple(t for pair in p for t in pair), c) for p, c in terms.items() if c]

def spatial(s):
    if not s:
        return [((), ())]
    out = []
    for a, b in ((0, 1), (1, 0)):
        for u, v in product((1, -1), repeat=2):
            i = min(u * t[a] for t in s)
            j = min(v * t[b] for t in s)
            for h in range(1 + int(any(t[2] for t in s))):
                t = tuple((u * x[a] - i, v * x[b] - j, x[2] ^ h) for x in s)
                k = tuple(sorted(range(len(t)), key=t.__getitem__))
                out.append((tuple(t[l] for l in k), k))
    z = min(x[0] for x in out)
    return [(t, k) for t, k in out if t == z]

def sig(a, b, u, v):
    l, m = len(u), len(v)
    same = tuple((i, l + v.index(x)) for i, x in enumerate(u) if x in v)
    return l, m, a, b, same

def lab(k):
    l, m, a, b, same = k
    rt = list(range(l))
    tr = {j: i for i, j in same}
    n = l
    for j in range(l, l + m):
        if j not in tr:
            tr[j] = n
            n += 1
        rt.append(tr[j])
    expr = [
        (tuple((rt[i], rt[j]) for i, j in zip(seq[::2], seq[1::2])), c) for seq, c in algebra(*k)
    ]
    return (a, tuple(rt[:l])), (b, tuple(rt[l:])), expr

def fmt(seq):
    return "[" + ",".join(map(str, seq)) + "]"

def render(k):
    (a, u), (b, v), exp = lab(k)
    rs = fmt(f"({fmt(key)},{c})" for key, c in exp)
    return f"⟨({a},{fmt(u)}),({b},{fmt(v)}),{rs}⟩".replace(" ", "")

def flat(k):
    return tuple(x for pair in k for x in pair)

def raw(u):
    assert len(u) % 2 == 0
    return len(u) // 2 + 16 * packed(u)

def tile(u):
    k, pt = u
    return k + 8 * (len(pt) + 16 * packed(pt))

def orient(x):
    i, j, z = x
    return -i, j, z

def chunks(n, k):
    return [(i, min(n, i + k)) for i in range(0, n, k)]

def joined(parts, F):
    if len(parts) == 1:
        return parts[0][2]
    j = len(parts) // 2
    a = parts[0][0]
    b = parts[j][0]
    c = parts[-1][1]
    return f"(@Verified.join {F} {a} {b-a} {c-b}\n  {joined(parts[:j],F)}\n  {joined(parts[j:],F)})"

def alpha(x):
    return "true" if x else "false"

def motions(tag, h, d):
    if tag=="rp":return (0,2,4,6)
    return range(16 if d else 8)

def move(x,t):
    a,b,z=x
    if t&8:a,b=b,a
    return (-a if t&1 else a,-b if t&2 else b,z ^ ((t>>2)&1))

def pixel(x):
    i,j,z=x
    j=2*j+z
    assert -16<=i<16 and -16<=j<16,x
    return (j+16)*32+i+16


def flatcell(x):
    i,j,z=x
    assert -16<=i<16 and -16<=j<16 and not z,x
    return (j+16)*32+i+16


def packed(u,cell=pixel):
    return sum(cell(x)<<(10*i) for i,x in enumerate(u))


def plane(u):
    return all(not x[2] for x in u)


def center(u):
    if not u:return ()
    a=max(0,max(x for x,y,z in u)-15)
    b=max(0,max(y for x,y,z in u)-(15 if plane(u) else 7))
    return tuple((x-a,y-b,z) for x,y,z in u)


def canonical(u):
    k=center(u)
    return packed(k,flatcell if plane(k) else pixel)


def label(u):
    return 2*(len(u)//2+16*canonical(u))+int(not plane(u))


def tx(b,k):
    if not b:return 0
    for i in range(16):
        w=tuple(move(x,i) for x in b)
        dx=k[0][0]-w[0][0]
        dy=k[0][1]-w[0][1]
        if tuple((x+dx,y+dy,z) for x,y,z in w)==k:
            return (i&3)+(i>>3)*4+8*flatcell((dx,dy,0))
    raise ValueError(b,k)


def motion_code(a):
    b,k=a
    q=center(b)
    assert len(b)==len(k)<=10
    # layer shift comes from the first entry
    flip=(q[0][2]^k[0][2]) if q else 0
    return (len(b)+(tx(q,k)<<4)+(canonical(b)<<17)+(packed(k)<<117)
            +(flip<<217)+(int(not plane(b))<<218))


def decode_tile(v):
    v=int(v)
    return v%8,tuple(((v>>(7+11*i)&31)-16,(v>>(12+11*i)&31)-16,v>>(17+11*i)&1)
                     for i in range(v//8%16))


def layouts(data):
    for j in range(14,42):
        rp=j>=34
        if rp:
            h,d=2*((j-34)%4),0
            v=int(j>=38)
        else:
            v=(j-14)//10
            i=(j-14)%10
            h=[0,0,1,3,3][i%5]+(4 if i>=5 else 0)
            d=[1,-1,0,1,-1][i%5]
        V=[(decode_tile(op),range(int(n))) for op,n in data['k'+str(j)]]
        yield ('rp' if rp else 'g',v,h,d),V


def witnesses():
    A=np.load("inputs/IrisStart.npz",allow_pickle=False)
    B=np.load("inputs/IrisEnd.npz",allow_pickle=False)
    return A,B


def station(A,B):
    return sorted(set(int(k) for D in (A,B) for k,y in D['eq'] if y))


def recentre(v):
    a,u=decode_tile(v)
    t=[]
    for i,d in enumerate([16,8]):
        delta=max(0,max(p[i] for p in u)-(d-2))
        t.append(min(delta,min(p[i] for p in u)+(d-1)))
    return a,tuple((x-t[0],y-t[1],z) for x,y,z in u)


def edges(u,plane_edges=True,rungs=True):
    s=set()
    for x,y,z in u:
        if plane_edges:
            for dx,dy in ((1,0),(0,1),(-1,0),(0,-1)):
                s.add(tuple(sorted(((x,y,z),(x+dx,y+dy,z)))))
        if rungs:s.add(((x,y,0),(x,y,1)))
    return sorted(s)


def turn(u, d, tag):
    a, A = u
    if tag == "rp":
        p = tuple(move(orient(x), d) for x in A)
        p = tuple((-1 - x, y, z) for x, y, z in p)
    else:
        p = tuple(move(x, d) for x in A)
    return a, p

def all_products(h, blocks):
    for (tag, vector, h1, d), V in blocks:
        group = motions(tag, h1, d)
        label = [(a, tuple(map(orient, r)) if tag == "rp" else r) for (a, r), _ in V]
        turns = [[turn(z, j, tag) for j in group] for z, _ in V]
        for i, u in enumerate(label):
            for v in turns[: i + 1]:
                if tag == "rp" and (len(u[1]) + len(v[0][1])) % 2:
                    continue
                for b in v:
                    yield u, b
    for a in h:
        _,w=recentre(a)
        for e in edges(w):
            yield (0,e),(3,w)

@lru_cache(None)
def places(s):
    return tuple((b, tuple(s[i] for i in p)) for b, p in spatial(s))

def pairlist(v):
    return tuple(sorted((x, y) if x < y else (y, x) for x, y in zip(v[::2], v[1::2])))

def change_code(z):
    assert len(z) <= 10 and len(z) % 2 == 0

    def n(a):
        return sum(x << (4 * i) for i, x in enumerate(a))

    return len(z) // 2 + (n(z) << 4) + (n(flat(pairlist(z))) << 44)

def enumerate_products(h, blocks):
    ats = {}
    chars = {}
    tags = {}
    words = {}

    def addword(u):
        w = raw(u)
        if w in words:
            return words[w]

        def choice(b, k):
            z = tuple(k.index(x) for x in u)
            return pairlist(z), b, k, z

        pairs, b, k, z = min(choice(b, k) for b, k in places(tuple(sorted(u))))
        r = ats.setdefault((b, k), len(ats))
        p = chars.setdefault(z, len(chars))
        m = tuple((b[i], b[j]) for i, j in pairs)
        words[w] = (r, p, m)
        return words[w]

    left = {}
    ps = set()
    for count,(l, r) in enumerate(all_products(h, blocks)):
        if count%500000==0:print(count,len(words),len(ats),len(chars),len(tags),flush=True)
        i = left.setdefault(l, len(left)) * 100000 + left.setdefault(r, len(left))
        assert len(left) < 100000
        if i in ps:
            continue
        ps.add(i)
        (a, U), (b, V) = l, r
        k = sig(a, b, U, V)
        tags.setdefault(k, len(tags))
        v = U + V
        for seq, m in algebra(*k):
            q = tuple(v[x] for x in seq)
            addword(q)

    print(
        len(ps),
        "products",
        len(words),
        "matching keys",
        len(ats),
        "motions",
        len(chars),
        "pairings",
        len(tags),
        "templates",
        flush=True,
    )
    return ats, chars, tags, words

def purekeys():
    c=[]
    for p in sorted(SINGLE.glob("Codes[0-9]*.lean"),key=lambda x:int(x.stem[5:])):
        i=int(p.stem[5:])
        assert len(c)==i
        c.extend(parse(p.read_text(),'part'+str(i))[:8192])
    return c[:159995]


def indexing(words):
    old={2*c:i for i,c in enumerate(purekeys())}
    extra={ast.literal_eval(s) for s in Path("inputs/IrisLabels.txt").read_text().splitlines()}
    allkeys={w[2] for w in words.values()}|extra
    val={m:label(flat(m)) for m in allkeys}
    new=sorted((m for m in allkeys if val[m] not in old),key=lambda m:(len(m),m))
    n=(len(new)+511)//512
    ids={m:i for i,m in enumerate(new)}
    for m,x in val.items():
        if x in old:ids[m]=old[x]+512*n
    print("labels",len(allkeys),"new",len(new),"pages",n,"highest",max(ids.values()))
    return ids,[val[m] for m in new],n


def precompute():
    A,B=witnesses()
    ats,chars,tags,words=enumerate_products(station(A,B),list(layouts(B)))
    with (TMP/'iris-grid.pkl').open('wb') as fp:pickle.dump((ats,chars,tags,words),fp)
    ids,vals,n=indexing(words)
    print('motions',len(ats),max(motion_code(a).bit_length() for a in ats))
    assert len(ats)<=2**18 and len(chars)<=2**15 and len(tags)<=4096


def load():
    with (TMP/'iris-grid.pkl').open('rb') as f:return pickle.load(f)


if __name__=="__main__":precompute()
