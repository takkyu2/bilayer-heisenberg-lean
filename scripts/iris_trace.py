"""Bilinear Pauli contractions of the two-layer derivation through degree five.
The stencil rule index follows the single-layer generator in takkyu2/square-xxz-lean.
"""
from collections import Counter
from pathlib import Path
from itertools import permutations
import pickle
from scripts.iris_grid import (
    TMP,raw,flat,sig,algebra,places,pairlist,turn,tile,packed,edges,fmt,load,indexing,
    station, witnesses, recentre, chunks, motion_code, label, plane, purekeys,
)
from scripts.iris_mix import Section,SimpleNamespace
OUT=Path("Bilayer/Iris/Trace")

def atoms(v):
    return 1 if len(v) % 2 else 2

def images(v):
    u = tuple(a for a in v if a < 2)
    if len(v) == 1:
        return [((1-v[0], v[0]), 1)]
    if len(v) == 2:
        a, b = v
        if len(u) == 2:
            return [((b,), 2), ((a,), -2)]
        if b < 2:
            return [(x,-k) for x,k in images((b,a))]
        d = 1-a
        return [((d,a,b),1), ((a,d,b),-1)]
    a, b, c = v
    if c < b:
        return images((a,c,b))
    if len(u) == 2:
        return [] if a >= 2 else [((b,c),1), ((a,c),-1)]
    if a < 2:
        return [((a,1-a,b,c),-1)]
    d = 1-b
    return [((b,d,a,c),-1), ((d,c,a,b),-1), ((c,b,a,d),-1)]

def tiles(v):
    return tile((atoms(v),v))


def rules():
    out={}
    for n in [1,2,3]:
        for v in permutations(range(n+1),n):
            if not any(i<2 for i in v):
                continue
            if [i for i in v if i>=2]!=list(range(2,max(v)+1)):
                continue
            out[v]=len(out)
    return out


def move_to(u,r):
    return tuple((x+r[0],y+r[1],z) for x,y,z in u)


def grow(C):
    table=rules()
    jumps=[]
    result=[Counter() for _ in range(len(C)+1)]
    for j,Q in enumerate(C):
        walks=[]
        for u,c in sorted(Q.items(),key=lambda it:tiles(it[0])):
            groups=[]
            for d in [0,1]:
                items=[]
                for x,y in edges(u,not d,d):
                    p=(x,y)+tuple(z for z in u if z!=x and z!=y)
                    v=tuple(p.index(z) for z in u)
                    items.append((table[v],packed(p),str(y[0]==x[0]).lower()))
                    for q,k in images(v):
                        w=tuple(p[i] for i in q)
                        result[j+d][w]+=c*k
                groups.append(items)
            walks.append(groups)
        jumps.append(walks)
    return jumps,[{k:v for k,v in q.items() if v} for q in result]


def columns():
    C=[[{((0,0,0),):1}]]
    H=[]
    for k in range(3):
        walk,result=grow(C[-1])
        H.append(walk)
        C.append(result)
    return C,H


def prices():
    raw=Counter()
    for l in Path("docs/layer-coefficients.txt").read_text().splitlines()[2:]:
        n,x,y,p=map(int,l.split())
        i,j=sorted([abs(x),abs(y)],reverse=True)
        raw[n,i,j]+=p
    return {k:v for k,v in sorted(raw.items()) if v}


def positions(i,j):
    return (-i//2,-j//2),(-i//2+i,-j//2+j)


def centered(C,r):
    return [((atoms(u),move_to(u,r)),x) for u,x in sorted(C.items(),key=lambda it:tiles(it[0]))]


def pairs(C):
    for n,i,j in prices():
        a,b=positions(i,j)
        for p,U in enumerate(C[n//2]):
            for q,V in enumerate(C[(n+1)//2]):
                yield (n,i,j,p,q),centered(U,a),centered(V,b)


def acquire():
    C,H=columns()
    fee=prices()
    print("dimensions",[[len(x) for x in col] for col in C])
    print("prices",Counter(k[0] for k in fee))
    products=Counter()
    counts=Counter()
    for (n,i,j,p,q),u,v in pairs(C):
        products[n]+=len(u)*len(v)
        counts[n,i,j]=max(counts[n,i,j],len(u)*len(v))
    print(products,counts.most_common(5))
    _,_,_,old=load()
    ids,codes,nPages=indexing(old)
    del old
    tags={};words={};ats={};chars={}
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


    def prod(A,B):
        (a,U),(b,V)=A,B
        k=sig(a,b,U,V)
        tags.setdefault(k,len(tags))
        v=U+V
        for seq,m in algebra(*k):addword(tuple(v[x] for x in seq))

    for key,U,V in pairs(C):
        for u,x in U:
            for v,y in V:
                prod(u,v)
    print('templates',len(tags),'words',len(words),'locations',len(ats),'chars',len(chars))
    print('bits',max(motion_code(a).bit_length() for a in ats))
    keys={x[2] for x in words.values()}
    allids={k:v for k,v in ids.items() if k in keys}
    base={2*x:i+512*nPages for i,x in enumerate(purekeys())}
    for k in keys-set(allids):
        t=label(flat(k))
        if t in base:allids[k]=base[t]
    extra=sorted(keys-set(allids),key=lambda m:(len(m),m))
    print('extra',len(extra),len(keys),extra[:2])
    local=sorted(keys&set(allids),key=allids.get)+extra
    ctx=SimpleNamespace(ats=ats,chars=chars,tags=tags,words=words,
          ids={k:i for i,k in enumerate(local)},local=local,global_ids=allids,
          pages=512,sizes=[],total=Counter())
    with (TMP/"iris-trace.pkl").open("wb") as fp:pickle.dump(ctx,fp)
    combined=[Counter() for _ in range(6)]
    for (n,i,j,p,q),U,V in pairs(C):
        t=Section(ctx)
        for u,x in U:
            for v,y in V:
                t.add(u,v,x*y)
        for k,a in t.parts.items():
            combined[p+q][k]+=(-1)**(i+j)*(2**(5-n))*fee[n,i,j]*a
    for p,row in enumerate(combined):
        result={}
        for k,a in row.items():
            if a:result[allids[local[k]]]=a
        print('p',p,'size',len(result),'l1',
            sum(abs(a)*3**len(local[k]) for k,a in row.items())/(384*2**64))
        (TMP/f"irisF{p}.txt").write_text("".join(
            f"{k} {a}\n" for k,a in sorted(result.items())))


if __name__=="__main__":acquire()
