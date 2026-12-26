"""Generate in-plane integer checks for the two fixed spatial witnesses.

The files in Single/XXZ/Atlas supply geometry, product rules and table addresses.
Only the integer factors and the resulting sums have to change. Every address
and each sum is checked again by Lean against the new factors.
"""
import argparse
from collections import defaultdict
from pathlib import Path
from functools import lru_cache
import re

import numpy as np

SINGLE = Path("Single/XXZ/Atlas")
GROUPS = dict(Scalar=(0,5), Vector=(5,10), Wall=(10,12), Strip=(12,14))
PAGES = 313


def parse(text, name):
    # All the non-leaf nodes are written after their children.
    lines = [x for x in text.splitlines() if re.match('^def '+name+r'(?:P\d+_\d+)? ',x)]
    if not lines: raise ValueError(name)
    last = lines[-1]
    if 'Nat.land' not in last:
        assert len(lines)==1 and '(0:ℕ)' in last
        return []
    mask = int(last.split('Nat.land ')[1].split()[0])
    n = int(last.split('(Nat.mod k ')[1].split(')')[0])
    bits = mask.bit_length()
    assert mask+1==1<<bits
    tab = {}
    for row in lines:
        key = row.split(' ')[1]
        out = []
        for v in re.findall('0x[0-9a-f]+|'+name+r'P\d+_\d+',row.split(':=',1)[1]):
            if v in tab:out.extend(tab[v])
            else:
                u=int(v,16)
                out.extend((u>>(bits*k))&mask for k in range(n))
        tab[key]=out
    return tab[name]


def decode_slice(text,name):
    data = parse(text,name+'Data')
    head = parse(text,name+'Head')
    bound = int(text.split('18)) (Int.ofNat ')[1].split(')')[0])
    return [(i&262143,(i>>18)-bound) for i in data[:head[PAGES]]]


def uncode(u):
    d=u%8; n=u//8%16
    ps=[(u>>(7+11*i))&2047 for i in range(n)]
    assert all(x<1024 for x in ps)
    return d,ps


def oldcode(u,rp):
    d,ps=uncode(int(u))
    if rp:ps=[(p//32)*32+32-p%32 for p in ps]
    return d+8*len(ps)+128*sum(p<<(10*i) for i,p in enumerate(ps))


def template():
    factors={}
    for f in SINGLE.glob('Products[0-9]*.lean'):
        for i,seq in re.findall(r'^def t(\d+) : Template := (.*)$',f.read_text(),re.M):
            factors[int(i)] = [int(c) for c in re.findall(r'\],(-?\d+)\)',seq)]
    assert len(factors)>1000
    return factors


def family(data,name):
    a,b=GROUPS[name]
    src=(SINGLE/('Modes'+name+'.lean')).read_text()
    mp=next(x for x in src.splitlines() if x.startswith('def '+name+' : Family'))
    signs=re.findall(r'⟨(\.[a-z ]+),⟨.*?⟩\s*,\d+,\d+,\[([\d,\-]+)\],(\d+)⟩',mp)
    assert len(signs)==b-a
    mats=[]
    for j in range(a,b):
        md,sign,copies=signs[j-a]
        S=np.array([int(x) for x in sign.split(',')],dtype=object)*int(copies)
        keys=data['k'+str(j)]
        f=data['f'+str(j)]
        cols={oldcode(op,md.startswith('.half')):v.astype(object)*int(n)
                for (op,n),v in zip(keys,f,strict=True)}
        assert len(cols)==len(keys)
        mats.append((md,S,cols))
    return mats


def bands(name):
    out={}
    for f in SINGLE.glob(name+'Band[0-9]*.lean'):
        if 'By' in f.stem:continue
        cols=re.findall(r'⟨(\d+),(\[[0-9,]+\]),fun k =>',f.read_text())
        assert cols
        out[int(f.stem.split('Band')[1])]=[(int(p),img) for p,img in cols]
    return dict(sorted(out.items()))


def section(tables,left,right,diag,width,eq):
    i,j=np.triu_indices(len(left)) if diag else np.indices((len(left),len(right))).reshape(2,-1)
    val = np.zeros((len(i),width),dtype=object)
    for md,S,d in tables:
        zero = np.zeros_like(next(iter(d.values())))
        def arr(L):
            return np.stack([d.get(p,zero) for p,_ in L])
        A = (arr(left)@arr(right).T)[i,j]
        if md.startswith('.half'):
            lev=np.array([(-1)**((p//8)%16) for p,_ in left])
            tar=np.array([(-1)**((p//8)%16) for p,_ in right])
            A *= (lev[i]+tar[j])//2
        if diag:A *= 1+(i!=j)
        if width<len(S):
            assert not np.any(A)
            continue
        val[:,:len(S)] += A[:,None]*S[None,:]
    calls,words,labels=eq
    out=[0]*len(labels)
    for u,k in zip(val.ravel(),calls,strict=False):
        if u:
            m=k>>12
            for r,c in enumerate(RULE[k&4095]):
                out[words[m+r]>>33]+=u*c
    assert len(calls)>=val.size
    return out


def panel(name,a,b,mats,regions,verify=False):
    nm=name+'Band'+str(a)+'By'+str(b)
    text=(SINGLE/(nm+'.lean')).read_text()
    cols=decode_slice(text,nm+'Out')
    ids=[i for i,_ in cols]
    width=int(text.split(' '+nm+'Read '+nm+'Out := by')[0].split(' ')[-1])
    s=(parse(text,nm+'Hits'),parse(text,nm+'Words'),ids)
    values=section(mats,regions[a],regions[b],a==b,width,s)
    if verify:assert values==[v for i,v in cols],(nm,len(cols),values[:3],cols[:3])
    return nm,ids,values,width


def balanced(keys,seq):
    if len(seq)==1:return str(seq[0])
    mid=len(seq)//2
    return f"(bif Nat.ble k {keys[mid]-1} then "+balanced(keys[:mid],seq[:mid])+' else '+balanced(keys[mid:],seq[mid:])+')'


def reader(name,seq,span):
    bits=max(1,max(seq,default=0).bit_length())
    xs=list(range(0,len(seq),span))
    items=[hex(sum(c << (bits*j) for j,c in enumerate(seq[i:i+span]))) for i in xs]
    if not items:return f"def {name} (_ : ℕ) := (0:ℕ)"
    defs=[]
    keys=[];vals=[]
    for a in range(0,len(xs),12):
        b=min(a+12,len(xs))
        val=balanced(xs[a:b],items[a:b])
        if len(xs)>12:
            key=name+'Sub'+str(a)
            defs.append(f'def {key} (k : ℕ) := {val}')
            val='('+key+' k)'
        keys.append(xs[a]); vals.append(val)
    se=balanced(keys,vals)
    defs.append(f'def {name} (k : ℕ) := Nat.land {(1<<bits)-1} (Nat.shiftRight {se} (Nat.mul {bits} (Nat.mod k {span})))')
    return '\n\n'.join(defs)


def part(name,ids,values,pages=PAGES):
    bound=1 << max((abs(x).bit_length() for x in values),default=0)
    assert sorted(ids)==ids and all(0<=k<pages*512 for k in ids)
    head=[0]; data=[]
    for k,v in zip(ids,values,strict=True):
        while k>=len(head)*512:head.append(len(data))
        data.append(k+((v+bound)<<18))
    head+=[len(data)]*(pages+1-len(head))
    assert len(head)==pages+1
    return reader(name+'Data',data,48)+'\n\n'+reader(name+'Head',head,128)+f"""

def {name} : Slice :=
  ⟨fun i => Nat.land ({name}Data i) 262143,
   fun i => Int.sub (Int.ofNat (Nat.shiftRight ({name}Data i) 18)) (Int.ofNat {bound}),
   {name}Head⟩
"""


def show(xs):return '['+','.join(map(str,xs))+']'


def prepare(name,tables):
    conf=[]
    rect=[]
    for i,(mode,S,d) in enumerate(tables):
        copies=abs(int(S[0]))
        sign=show(int(x)//copies for x in S)
        rank=len(next(iter(d.values())))
        w=1+max(abs(int(v)) for vs in d.values() for v in vs).bit_length()
        dep=(rank-1).bit_length()
        bits=2*w+dep+1
        fmt=f'⟨{w},{bits},{rank},[⟨{rank},{w},0⟩]⟩'
        conf.append(f'⟨{mode},{fmt},{dep},{i},{sign},{copies}⟩')
        def packed(row):
            return hex(sum((int(x)+(1<<(w-1))) << (w*j) for j,x in enumerate(row)))
        rect.append(({p:packed(v) for p,v in d.items()},packed([0]*rank)))
    z='\n'.join(f'def {name}Null{i} : ℕ := {zero}' for i,(data,zero) in enumerate(rect))
    source=f"""def {name} : Family := {show(conf)}

theorem cert{name} : Certified {name} := certified (by decide +kernel)

{z}"""
    return source,rect


def region(name,a,rect,nodes):
    nm=name+'Band'+str(a)
    def node(p,v):
        row=[w.get(p,name+'Null'+str(i)) for i,(w,_) in enumerate(rect)]
        return f'⟨{p},{v},fun k => {balanced(list(range(len(rect))),row)}⟩'
    text=',\n  '.join(node(*n) for n in nodes)
    return nm,f"""def {nm} : Region := [
  {text}]

theorem ok{nm} : Good {name} {nm} := good (by decide +kernel)"""


class Generator:
    def __init__(self,side):
        self.data=np.load('inputs/Iris'+('Start' if side=='Left' else 'End')+'.npz',allow_pickle=False)
        self.side=side
        self.path=Path('Bilayer/Iris')/side
        self.path.mkdir(exist_ok=True,parents=True)
        self.total=defaultdict(int)
    def write(self,k,imports,body):
        nm='XY.Square.Layers.Atlas.Iris.'+self.side
        def imp(f):return f if '.' in f else 'Bilayer.Iris.'+self.side+'.'+f
        head='module\n\n'+'\n'.join('public import '+imp(x) for x in dict.fromkeys(imports))
        head+=f"""

/-! Generated by scripts/iris.py. All indices and products are rechecked. -/
@[expose] public section
noncomputable section
namespace {nm}
open Dots.Atlas (Family Region Good Certified good certified Slice testCross testCorner spread forms join)
open Dots.Atlas.Singlet (codes pageCount catalog)

set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 1048576

"""
        s=head+body.rstrip()+'\n\nend '+nm+'\n'
        out=self.path/(k+'.lean')
        if not out.exists() or out.read_text()!=s:out.write_text(s)
    def generate(self,name,pilot):
        mats=family(self.data,name)
        body,rect=prepare(name,mats)
        root='Modes'+name
        self.write(root,['Bilayer.Reduction.Patch','XXZ.Atlas.Catalog'],body)
        r=bands(name)
        for a,nodes in r.items():
            nm,s=region(name,a,rect,nodes)
            self.write(nm,[root],s)
        deps=[]
        count=0
        for a in r:
            for b in r:
                if b>a:continue
                if pilot and (a,b) not in ((0,0),(list(r)[1],0),(list(r)[1],list(r)[1]),(max(r),max(r)),(max(r),0)):continue
                nm,ids,v,width=panel(name,a,b,mats,r)
                diag=a==b
                for i,u in zip(ids,v):self.total[i]+=(1 if diag else 2)*u
                k=name+'Band'+str(a);l=name+'Band'+str(b)
                text=part(nm+'Out',ids,v)
                goal=('testCorner' if diag else 'testCross')+f' codes pageCount catalog {name} {k}'+('' if diag else ' '+l)
                pf=(f'corner_done cert{name} ok{k}' if diag else f'panel_done ok{l}')
                text+=f"""
theorem chk{nm} :
    {goal} {width} Dots.Atlas.Singlet.{nm}Read {nm}Out := by
  decide +kernel

def {nm} := spread {nm}Out

theorem ok{nm} : Cross codes pageCount {name} {k} {l} {nm} :=
  {pf} chk{nm}"""
                self.write(nm,[k,l,'XXZ.Atlas.'+nm],text)
                deps.append(nm)
                count+=len(v)
        print(name,len(deps),count,flush=True)
        if not pilot:
            body=(SINGLE/(name+'Form.lean')).read_text().split('set_option maxRecDepth 16384')[1].split('end XY.')[0].strip()
            body=body.replace('Earns codes','Profits codes').replace('Good.join','Dots.Atlas.Good.join')
            self.write(name+'Form',deps,body)

    def run(self,pilot):
        for s in GROUPS:self.generate(s,pilot)
        if not pilot:
            parts=list(GROUPS); forms=[i+'Form' for i in parts]
            body="""def revenue := join (join gainScalar gainVector) (join gainWall gainStrip)

theorem earns : Profits codes pageCount revenue :=
  (earnsScalar.add earnsVector).add (earnsWall.add earnsStrip)"""
            self.write('Full',forms,body)
            values=''.join(f'{i} {v}\n' for i,v in sorted(self.total.items()) if v)
            (Path('.lake/tmp')/('iris'+self.side+'.txt')).write_text(values)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('side',choices=['Left','Right'])
    ap.add_argument('--pilot',action='store_true')
    args=ap.parse_args()
    RULE=template()
    Generator(args.side).run(args.pilot)
