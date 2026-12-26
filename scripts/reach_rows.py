"""Propose exact integer displacement tables for the third energy moment.

Run at the Lake project root. The proof recomputes both the walks and
the local operators. Only paths reaching the origin's neighbourhood matter.
"""
from pathlib import Path
from functools import lru_cache
from collections import defaultdict
import argparse
from scripts import moments as mo

@lru_cache(None)
def paths(m, b):
    if not m:
        return {(0,0,b):1}
    d=defaultdict(int)
    for r,k in paths(m-1,b).items():
        for t in mo.dirs[:4]:
            d[mo.rel(mo.move(r,t))]+=k
    return d


def series(m,b,turn):
    v=paths(m,b)
    if turn:
        u=defaultdict(int,paths(m+2,b))
        for r,c in v.items():
            for x in (-1,1):
                for y in (-1,1):
                    u[mo.rel(mo.move(r,(x,y,0)))]-=4*c
        v=u
    d=defaultdict(int)
    for (x,y,z),c in v.items():
        if not c or x+y+z>3:continue
        for i,s,n in local((x,y,z)):
            d[i,s]+=c*n
    return [(i,s,t) for (i,s),t in sorted(d.items()) if t]


@lru_cache(None)
def local(r):
    a,b,c,d=[mo.scalar_mom(g,r,3) for g in (0,1,-1,2)]
    out=[]
    for i in set(a)|set(b)|set(c)|set(d):
        y=(c[i]+b[i])/2-a[i]
        t=(b[i]-c[i])/2
        z=(d[i]-a[i]-4*y-2*t)/6
        for j,v in enumerate([a[i],t-z,y,z]):
            if v:
                assert int(v*96)==v*96
                out.append((i,j,int(v*96)))
    return out

def generate(turn):
    fname="turn" if turn else "wide"
    name="Tilt" if turn else "Plain"
    s="""module

public import Bilayer.Reach.Cross

@[expose] public section
noncomputable section
namespace Bilayer.Reach
open Bilayer.Dynamic

/-! Values proposed by scripts/reach_rows.py and independently evaluated below. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 120000000

"""+f"namespace {name}\n\n"
    match=""
    proof=""
    for m in range((9 if turn else 11)):
        for b in (0,1):
            v=series(m,b,turn)
            nm=f'r{m}_{b}'
            t=str(bool(b)).lower()
            s+=f"def {nm} : Lin :=\n  {mo.literal(v)}\n\n"
            s+=f"theorem ok_{nm} : {fname} {m} {t} = {nm} := by\n  exact eq_of_beq (by decide +kernel)\n\n"
            match+=f"  | {m},{t} => {nm}\n"
            proof+=f"  · exact ok_{nm}.symm\n"
    s+=f"""def cached : ℕ → Bool → Lin
{match}  | m,b => {fname} m b

theorem cached_eq (m : ℕ) (b : Bool) : cached m b = {fname} m b := by
  unfold cached
  split
{proof}  · rfl

end {name}
end Bilayer.Reach
"""
    return name,s

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,default=Path("Bilayer/Reach"))
    parser.add_argument("--write",action="store_true")
    args=parser.parse_args()
    for t in (False,True):
        n,s=generate(t)
        file=args.out/(n+".lean")
        if args.write:file.write_text(s)
        if s!=file.read_text():raise RuntimeError("mismatch: "+n)
        print("OK",n)
