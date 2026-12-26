"""Exact integer addition after rounding only the polynomial evaluation.
All rounding costs will be accounted for by global bounds in Lean.
"""
from collections import Counter
from scripts.iris_grid import TMP,witnesses,purekeys,load,indexing

PRICE=384*2**64
UNIT=2**46
P=3*125*2**96
FRONT=199*512
FULL=512*512


def terms(tag):
    return Counter(dict(tuple(map(int,row.split())) for row in
                        (TMP/("iris"+tag+".txt")).read_text().splitlines()))


def tables():
    ids,first,n=indexing(load()[3])
    assert n==199
    codes=first+[0]*(FRONT-len(first))+[2*k for k in purekeys()]
    assert len(codes)<=FULL
    weights=[3**(k//2%16) for k in codes]+[1]*(FULL-len(codes))
    return ids,weights


def fundamental():
    ids,w=tables()
    r=ids[(((0,0,0),(0,0,1)),)]
    print("rung",r)
    print("F",[(j,sum(abs(x)*w[k] for k,x in terms(f"F{j}").items())) for j in range(6)])
    for tag,N in zip(("Start","End"),witnesses()):
        last=tag=="End"
        h=11 if last else 0
        lam=int(N["energy"])
        G=Counter()
        for j in range(6):
            mul=round((P//PRICE)*(h**j)/500**j)
            assert P%PRICE==0
            for k,x in terms(f"F{j}").items():G[k]+=mul*x
        for k,x in terms("Right" if last else "Left").items():G[k+FRONT]-=x*(P//2**95)
        if last:
            for k,x in terms("Mix").items():G[k]-=x*(P//2**96)
        G[FRONT+1]+=lam*(P//(4*UNIT))
        G[r]+=lam*h*(P//(8000*UNIT))
        for k,x in terms("Stat"+tag).items():G[k]-=x*(P//(UNIT*(500 if last else 1)))
        const=G.pop(FRONT)
        fee=sum(abs(x)*w[k] for k,x in G.items())
        print(tag,lam,const,fee)
        print("coeffs",len(G),"constant",const/P,"l1",fee/P,
              "lower",const/P-fee/P+lam/UNIT*(.33438925+.0287725*h/500)-.020730687048360934)
        print("top",sorted(G.items(),key=lambda z:-abs(z[1]))[:4])
        yield tag,lam,const,fee,G,w,r


if __name__=="__main__":list(fundamental())
