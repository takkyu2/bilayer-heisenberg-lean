"""Finite certificates of the mixed commutator products.

At a fixed displacement degrees p and q of the two columns are contracted
separately. Intervals of rows are reassembled with Rect.stack.
"""
from collections import Counter
import pickle
from scripts.iris_derivative import emit, grid
from scripts.iris_grid import TMP,fmt,label,flat,tile
from scripts.iris_trace import OUT,columns,prices,positions,centered
from scripts import iris_mix as atlas

BASE='Iris.Trace.'


def emit_table(name,deps,body):
    def dep(d):
        if d.startswith('Atlas.'):return BASE+d[6:]
        return {'AtlasMotions':'Duplex.Motions','AtlasFast':'XXZ.AtlasFast'}[d]
    imports=''
    if name.startswith(('Products','Library')):
        imports="open Dots (Template)\nopen Dots.Atlas (Proof fast)"
    elif name.startswith(('Positions','Permutations')):
        imports="open Dots (Verified scanned)\nopen Dots.Atlas (Checked)\nopen XY.Square.Layers.Both.Atlas (motion)"
    emit(name,list(map(dep,deps)),body,imports)


def dictionary(ctx):
    atlas.emit=emit_table
    try:
        atlas.matrices(ctx.ats,ctx.chars,ctx.tags)
    finally:
        atlas.emit=normal_emit
    cells=[label(flat(m)) for m in ctx.local]
    emit("Codes",["Duplex.Translate"],atlas.reader("codes",cells,n=48))
    emit("Catalog",[BASE+s for s in ("Codes","Positions","Permutations","Fresh","Library")],
         "def book : Atlas.Book := ⟨positions,permutations,rules,extra⟩")


normal_emit=atlas.emit


def text_vectors(n,i,j,C):
    a,b=positions(i,j)
    s=f"D{n}X{i}Y{j}"
    txt=[]
    tab=[]
    for direction,shift,k in [("L",a,n//2),("R",b,(n+1)//2)]:
        row=[]
        for t,col in enumerate(C[k]):
            u=centered(col,shift)
            name=direction+s+"Z"+str(t)
            v=[f"({tile(op)},{x})" for op,x in u]
            txt.append(f"def {name} : Bands.Spins.Terms := "+grid(v))
            ref=f"p{k}_{t}" if k else "Bands.Spins.initial"
            row.append((u,name,ref))
        tab.append(row)
    for p,(_,l,lp) in enumerate(tab[0]):
        for q,(_,r,rq) in enumerate(tab[1]):
            x=f"m{s}P{p}Q{q}"
            txt.append(f"theorem {x} : matchesAt ({i},{j}) ({a[0]},{a[1]}) {lp} {rq} {l} {r} := by decide +kernel")
    return s,txt,tab


def ledger(name,parts,zeros):
    keys=sorted(parts) if zeros else sorted(k for k,v in parts.items() if v)
    bits=max((1+abs(parts[k]).bit_length() for k in keys),default=1)
    bias=1<<(bits-1)
    assert all(0<=i<8192 for i in keys)
    cells=[k+((parts[k]+bias)<<13) for k in keys]
    txt=atlas.reader(name+"Data",cells,n=80)
    return txt+f"""

def {name} : LedgerRow :=
  ⟨fun i => Nat.land ({name}Data i) 8191,
    fun i => Int.sub (Int.ofNat (Nat.shiftRight ({name}Data i) 13)) {bias},{len(keys)}⟩"""


def omit(u,v):
    p,q=u[1],v[1]
    return len(p)%2!=len(q)%2 and not any(x in q for x in p)


def checked(ctx,n,i,j,s,p,q,left,right,limit):
    U,l,lp=left
    V,r,rq=right
    k=f"{s}P{p}Q{q}"
    txt=[]
    rs=[]
    starts=[]
    for a,(u,x) in enumerate(U):
        costs=sum(not omit(u,v) for v,y in V)
        rs.append((a,1+(len(V)+costs*6)//10))
    count=0
    start=0
    for a,w in rs:
        if count+w>limit and a>start:
            starts.append((start,a))
            start=a
            count=0
        count+=w
    starts.append((start,len(U)))
    sizes=[]
    def run(a,b,rows,suffix):
        if len(rows)>1:
            m=len(rows)//2
            cut=rows[m][0]
            fl,gl,dl=run(a,cut,rows[:m],suffix+"A")
            fr,gr,dr=run(cut,b,rows[m:],suffix+"B")
            gl.update(gr)
            return f"(Rect.stack {cut-a} {fl} {fr})",gl,f"(Dots.sumR {dl} {dr})"
        E=atlas.Section(ctx)
        offsets=[]
        for u,x in U[a:b]:
            offsets.append(len(E.calls))
            for v,y in V:
                if not omit(u,v):E.add(u,v,x*y)
        local={k:m for m,k in enumerate(sorted(E.parts))}
        labels=[j+(local[z]<<33) for j,z in E.words]
        kk=k+suffix
        d="t"+kk
        msg=[ledger(d,E.parts,True)]
        for t,values in [("hits",E.calls),("words",labels)]:
            msg.append(atlas.reader(t+kk,values,n=96))
        if not suffix:
            rowsref=l
        else:
            rowsref=f"(({l}.drop {a}).take {b-a})"
        msg.append(f"""def read{kk} : Dots.Atlas.Script := ⟨hits{kk},words{kk}⟩

theorem pass{kk} : exactCheck codes book read{kk} {rowsref} {r} {fmt(offsets)} {d} := by
  decide +kernel

theorem ok{kk} : Rect codes {rowsref} {r} {d}.post :=
  exact_done pass{kk}""")
        txt.append("\n\n".join(msg))
        sizes.append((E.active,len(labels),len(local)))
        return "ok"+kk,E.parts,d+".post"

    proof,parts,expression=run(0,len(U),starts,"")
    txt.append(f"""def paid{k} := {expression}

theorem paid{k}_ok :
    Comes codes paid{k} (fun w => contraction w {lp} {rq} ({i},{j})) :=
  contract_ok m{k} {proof}""")
    return txt,parts,sizes


def generate(ctx,pilot):
    C,_=columns()
    stats=Counter()
    for n,i,j in prices():
        if pilot and (n,i,j) not in [(0,0,0),(2,1,1),(5,0,0),(5,5,0)]:continue
        s,body,tab=text_vectors(n,i,j,C)
        emit("Terms"+s,[BASE+"Vector",BASE+"Codes"],"\n\n".join(body))
        for p,left in enumerate(tab[0]):
            for q,right in enumerate(tab[1]):
                if pilot and n==5 and (p,q) not in [(0,0),(0,1),(1,0),(2,3)]:continue
                msg,parts,sizes=checked(ctx,n,i,j,s,p,q,left,right,1240)
                nm=f"Area{s}P{p}Q{q}"
                emit(nm,[BASE+"Terms"+s,BASE+"Catalog"],"\n\n".join(msg))
                nbytes=(OUT/(nm+".lean")).stat().st_size
                stats[n]+=sum(r[0] for r in sizes)
                if pilot or nbytes>120000:
                    print(nm,nbytes,'bytes',len(sizes),max(sizes),sum(x[0] for x in sizes),flush=True)
    print("active",stats)


def read():
    with (TMP/"iris-trace.pkl").open("rb") as fp:return pickle.load(fp)


if __name__=="__main__":
    import argparse
    cli=argparse.ArgumentParser()
    cli.add_argument("--pilot",action="store_true")
    cli.add_argument("--areas",action="store_true")
    args=cli.parse_args()
    ctx=read()
    if not args.areas:dictionary(ctx)
    generate(ctx,args.pilot)
