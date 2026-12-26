"""Compute proposed endpoint residuals. The Lean files establish all identities.

Uses the packed-integer tables of scripts.iris, iris_mix, iris_trace and
iris_station. The two endpoints are checked against the same operator index.
"""
from pathlib import Path
from scripts.iris_balance import fundamental,FULL
from scripts.iris_grid import joined,chunks
from scripts.iris_mix import tree,reader

OUT=Path("Bilayer/Iris")


def emit(tag,name,deps,body):
    def qualify(t):
        if "." not in t:return f"Bilayer.Iris.{tag}."+t
        if t.startswith("XXZ."):return t
        return "Bilayer."+t
    src=OUT/tag
    src.mkdir(exist_ok=True)
    imports="\n".join("public import "+qualify(d) for d in deps)
    (src/(name+".lean")).write_text(f"""module

{imports}

/- Generated with scripts.iris_balance and scripts.iris_receipt. -/
@[expose] public section
noncomputable section
namespace XY.Square.Layers.Both.Atlas.{tag}
open Dots (Verified scanned Index)
open Dots.Atlas (rates Pages spread sumNat)

set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 60000
set_option linter.style.longLine false

{body.strip()}

end XY.Square.Layers.Both.Atlas.{tag}
""")


def batches(tag,cond,base,deps,cap,n,thm,overrides=None):
    imports=[]
    blocks=[]
    for i,j in chunks(512,cap):
        name=base+str(i)
        claims=[]
        lines=[]
        needed=[]
        for a in range(i,j,n):
            b=min(a+n,j)
            key=thm+"Line"+str(a)
            steps="scanned (by decide +kernel)"
            if overrides and a in overrides:
                assert b==a+1
                more,steps=overrides[a]
                needed.extend(more)
            lines.append(f"theorem {key} : Verified {cond} {a} {b-a} := {steps}")
            claims.append((a,b,key))
        key=thm+"Block"+str(i)
        lines.append(f"theorem {key} : Verified {cond} {i} {j-i} :=\n  {joined(claims,cond)}")
        blocks.append((i,j,key))
        emit(tag,name,deps+needed,"\n\n".join(lines))
        imports.append(name)
    return imports,f"theorem {thm} : Verified {cond} 0 512 :=\n  {joined(blocks,cond)}"


def residue(tag,weights,G,total):
    size=8192
    pieces=[]
    deps=[]
    fee=[]
    for a,b in chunks(FULL,512):
        fee.append(sum(abs(G[k])*weights[k] for k in range(a,b)))
    assert sum(fee)==total and len(fee)==512
    for a,b in chunks(FULL,size):
        name=f"entry{a}"
        block=f"Pack{a}"
        data=[-G[i] for i in range(a,b)]
        bias=1<<max(abs(x).bit_length() for x in data)
        if bias>1:
            text=reader(name+"Key",[x+bias for x in data],n=64)
            text+=f"\n\ndef {name} (i : ℕ) := Int.sub (Int.ofNat ({name}Key i)) (Int.ofNat {bias})"
        else:
            text=f"def {name} (_ : ℕ) : ℤ := 0"
        emit(tag,block,["XXZ.AtlasDebit"],text)
        pieces.append(name)
        deps.append(block)
    exp=tree(0,len(pieces),"k",
      lambda j:f"({pieces[j]} (Nat.sub k {j*size}))",lambda m:m*size)
    emit(tag,"Residual",deps+["Duplex.Bounds","Iris.Mix.Codes"],f"""
def residual (k : ℕ) : ℤ := {exp}

{reader("fees",fee)}
theorem sum_fees : sumNat fees 512 = {sum(fee)} := by decide +kernel""")
    cond="(rates (unmarked Mix.codes) residual fees)"
    deps,proof=batches(tag,cond,"Fee",["Residual"],16,4,"all_fees")
    emit(tag,"Bound",deps,proof)


def signed(tag):
    left=tag=="Start"
    region="Left" if left else "Right"
    deps=["Residual","Duplex.Receipt","Iris.Station.Full",f"Iris.{region}.Full"]
    deps.extend(f"Iris.Trace.Basis{j}" for j in range(1 if left else 6))
    if not left:deps.append("Iris.Mix.Full")
    v="\n    ".join(f"(spread Sheet.Trace.basis{j})" for j in range(1 if left else 6))
    p=f"(liftPlane Layers.Atlas.Iris.{region}.revenue)"
    if left:comb=f"startPage {v}\n    Station.left {p} residual"
    else:comb=f"endPage {v}\n    Station.right {p} Mix.revenue residual"
    emit(tag,"Sum",deps,"def signed : Pages :=\n  "+comb)


def check_sum(tag,overrides=None):
    deps,proof=batches(tag,"(Dots.closed ∘ signed)","Test",["Sum"],8,1,"all_zero",overrides)
    emit(tag,"Final",deps+["Bound"],proof)


def main():
    for tag,lam,const,fee,G,w,r in fundamental():
        assert r==0 and max(G)<FULL
        residue(tag,w,G,fee)
        signed(tag)
        check_sum(tag)


if __name__=="__main__":main()
