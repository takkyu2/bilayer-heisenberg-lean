"""Regenerate only the frequency majorants around a fixed local certificate.

Read the integer operator, its multiplier and its two residual slopes from
an existing Triad module. The floating LP is not a bound. A fresh Lean
module must prove the six spectral inequalities and the new residue.
"""
import argparse
from ast import literal_eval
from collections import defaultdict
from pathlib import Path
import re
from types import SimpleNamespace as Obj

import numpy as np

from scripts import angular as ang, dual as dl, quintic as qt, reach


SCALE = 96 * 2**43


def read(path):
    text = path.read_text()
    def get(name):
        part = text.split("\ndef "+name+" :", 1)[1].split("\n\n")[0].split(":=",1)[1]
        return literal_eval(part.strip().replace("⟨","(").replace("⟩",")").replace("remainder","None"))
    q, w = (dict(zip((0,2,3),get(k))) for k in ("Q", "W"))
    q[4] = [(get("E"),0)]
    basic, extra = get("basic"), get("additional")
    totals = tuple(a+b for a,b in zip(basic,extra))
    ref,K,H,base,move,_ = get("witness")
    assert base == 12*totals[3] and move == 12000*totals[4]
    namespace = re.search(r"^namespace (\S+)$", text, re.M)[1]
    L = {(a,b):v for a,b,v in get("remainder")}
    module = ".".join(path.with_suffix("").parts[-4:])
    if not module.startswith("Bilayer."):
        # The input may be a freshly generated knot in a temporary directory.
        if namespace == "Bilayer.Triad."+path.stem:
            module = "Bilayer.Triad."+("High." if ref >= 1000 else "Low.")+path.stem
        else:
            raise ValueError(f"cannot infer the Lean module for {path}")
    return Obj(ref=ref,K=K,H=H,L=L,F=q,W=w,cost=base,extra=move,totals=totals,
               namespace=namespace,text=text,
               module=module)


def basis(v):
    def convert(pairs):
        return np.array(pairs).T.astype(float)*(96*4**np.arange(len(pairs)))/SCALE
    polys = {k:convert(row) for k,row in v.F.items()}
    slopes = {}
    for k,row in v.W.items():
        n = len(v.F[k])
        assert not row or len(row) == n-2
        slopes[k] = convert([(0,0)]*n) if not row else convert(row+[(0,0)]*2)*16
    return polys,slopes


def targets(v, g):
    def at(key):
        return sum(c*g**d for (k,d),c in v.L.items() if k == key)
    u,t,b,d,r = v.totals
    T = (2*(t+b)-at(27)/2)/SCALE
    U = (u-at(3)/(2*g))/SCALE
    return T,U,(d+1000*r)/(2*SCALE)


def solve(v, order, points, extra):
    g = v.ref/1000
    polys,slopes = basis(v)
    p = Obj(g=g,c=.112 if g<.2 else .081,u=.013 if g<.2 else .167,
            polys=polys,addition=slopes,sharp=True)
    old = ang.target
    block = qt.blocklp

    def dense(p,s,n,lo,points,polys,**kw):
        a = block(p,s,n,lo,points,polys,**kw)
        if not extra:
            return a
        b = block(p,s,n,lo,points*extra,polys,**kw)
        coarse = a.cut

        def cut(x,tol):
            (P,y),c = coarse(x,tol)
            if c>2e-6:
                return (P,y),c
            return b.cut(x,tol)
        a.cut = cut
        return a

    try:
        ang.target = lambda p: targets(v,g)
        qt.blocklp = dense
        return ang.solve(p,n=order,points=points)
    finally:
        ang.target = old
        qt.blocklp = block


def lifted(v,q,c,half):
    s = -2 if half else 2
    out = Obj(**vars(q))
    for k in ["a","d","altA","altD"]:
        p, a = getattr(q,k),getattr(c,k)
        setattr(out,k,[x+f+s*g+h for x,f,g,h in
                       zip(p,a+[0,0],[0]+a+[0],[0,0]+a)])
    out.F = dict(v.F)
    z = [(0,0)]
    for k,row in v.W.items():
        if row:
            out.F[k] = [(a+16*c+4*s*x+e, b+16*d+4*s*y+f)
                        for (a,b),(c,d),(x,y),(e,f) in
                        zip(v.F[k],row+2*z,z+row+z,2*z+row)]
    return out


def update(v,t,slack):
    q = dl.rounded_row(t,slack)
    assert v.F == q.F
    a,d,b,h = np.split(t.cost,4)
    c = Obj(a=dl.roundpoly(a), d=dl.roundpoly(d), altA=dl.roundpoly(b),
            altD=dl.roundpoly(h,SCALE/1000))
    basics,extra = dl.totals(q),ang.prices(c)
    totals = tuple(a+b for a,b in zip(basics,extra))
    u, t, b, d, r = (a-b for a,b in zip(totals,v.totals))
    L = defaultdict(int,v.L)
    L[27,0] += 4*(t+b)
    L[3,1] += 2*u
    return Obj(ref=v.ref,K=v.K,H=v.H,L=L,cost=v.cost+12*d,extra=v.extra+12000*r,
               q=q,c=c,basic=basics,additional=extra,
               tops={b:lifted(v,q,c,b) for b in [False,True]})


def cover(a,b):
    return qt.cover(a,b,degree=4,trial=reach.field_trial(0) if a.ref<1000
                    else (52416435,23059368),verbose=False)
def render(v,a,name):
    (u,s),(ub,sb) = qt.confirm(a.q,True)
    (l,t),(lb,tb) = qt.confirm(a.q,False)
    sharp = ang.spectral_tests(a.tops)
    theorem = v.text.split("theorem residue_eq :",1)[1].split("\nend ",1)[0]
    p = dl.price(a.q)
    return f"""module

public import {v.module}

/-! Reprice the spectral rows. The local operator is unchanged. -/
@[expose] public section
noncomputable section

namespace {v.namespace}.{name}
open Bilayer.Dynamic Block Signal Quintic Wide
open Bilayer.Reach
open Angular (Shift lifted endpoint)

set_option maxHeartbeats 0
set_option maxRecDepth 800000
set_option Elab.async false

def P : Price :=
  {p}

def basic : Totals := ⟨{','.join(map(str,a.basic))}⟩

theorem budget_ok : basic.check P := by decide +kernel

theorem plus_ok : Upper P Q E := by
  apply upper (w:={u}) (s:={dl.ls(s)}) (m:={ub}) (r:={dl.ls(sb)}) <;> decide +kernel

theorem minus_ok : Lower P Q E := by
  apply lower (w:={l}) (s:={dl.ls(t)}) (m:={lb}) (r:={dl.ls(tb)})
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Totals.moves budget_ok

def D : Shift :=
  ⟨{', '.join(dl.ls(x) for x in (a.c.a,a.c.d,a.c.altA,a.c.altD))}⟩

def additional : Totals := ⟨{','.join(map(str,a.additional))}⟩

def budget : Totals := Angular.combine basic additional

theorem shift_ok : Angular.check additional D := by decide +kernel

{sharp}def remainder : Lin :=
  {dl.litLin(a.L)}

def witness : Knot := ⟨{a.ref},{a.K},{a.H},{a.cost},{a.extra},remainder⟩

theorem residue_eq :{theorem}
end {v.namespace}.{name}
"""


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("files",nargs="+",type=Path)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--name",default="Dense")
    p.add_argument("--points",type=int,default=457)
    p.add_argument("--order",type=int,default=35)
    p.add_argument("--extra",type=int,default=4)
    p.add_argument("--write",action="store_true")
    a = p.parse_args()
    qt.R = dl.R = ang.R = SCALE
    if a.write:
        a.out.mkdir(parents=True,exist_ok=True)
    for path in a.files:
        v = read(path)
        print("old",v.ref,cover(v,v),flush=True)
        t = solve(v,a.order,a.points,a.extra)
        if t is None:
            raise ArithmeticError("infeasible LP")
        for slack in (1e-6,2e-6,3e-6,5e-6,8e-6,1.2e-5,2e-5,4e-5):
            knot = update(v,t,slack)
            try:
                text = render(v,knot,a.name)
            except ArithmeticError as err:
                print("retry",slack,str(err)[:80],flush=True)
                continue
            path = a.out/(path.stem+a.name+".lean")
            if a.write:
                path.write_text(text)
            if path.read_text()!=text:
                raise ValueError(path)
            print("updated",v.ref,slack,cover(knot,knot),path,flush=True)
            break
        else:
            raise ArithmeticError("no verified cover")


if __name__ == "__main__":
    main()
