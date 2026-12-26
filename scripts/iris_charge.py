"""Turn checked local products into the six exact marked moment coefficients.
Ordering of odd prices agrees with the orbit compression in Bilayer.Layer.Quoted.
"""
from scripts.iris_area import emit, BASE, read, prices
from scripts.iris_mix import sliceData
from scripts.iris_balance import terms


def gridpoint(n,i,j,v):
    k=f"D{n}X{i}Y{j}"
    l=n//2
    r=(n+1)//2
    proof=f"(Rectangle.empty codes ({i},{j}) v{r})"
    expr="[]"
    src=[]
    for p in reversed(range(l+1)):
        lp=f"p{l}_{p}" if l else "Bands.Spins.initial"
        block=f"(Stripe.empty codes ({i},{j}) {lp})"
        parts=[]
        for q in reversed(range(r+1)):
            a=f"{k}P{p}Q{q}"
            src.append(BASE+"Area"+a)
            parts.insert(0,"paid"+a)
            block=f"(Stripe.cons paid{a}_ok {block})"
        proof=f"(Rectangle.cons\n    {block}\n    {proof})"
        expr=f"(plusPoly [{','.join(parts)}] (Dots.blank :: {expr}))"
    name="charge"+k
    text=f"""def {name} : Series :=
  mulPoly ({v}) (mulPoly (priceFactor {n} {i} {j}) {expr})

theorem {name}_ok : Charged codes {n} [(({i},{j}),{v})] {name} :=
  Ticket.pay (deliver (i:={i}) (j:={j}) v{l}_ok v{r}_ok {proof} (by decide) (by decide)) ({v})"""
    return src, text, name, name+"_ok"


def unite(group):
    if len(group)==1:return group[0]
    t=len(group)//2
    a,b=unite(group[:t])
    x,y=unite(group[t:])
    return f"(plusPoly {a} {x})",f"(Charged.merge {b} {y})"


def collect(n):
    pp=prices()
    keys=sorted([k for k in pp if k[0]==n],reverse=bool(n%2))
    if not keys:raise ValueError(n)
    deps=["Duplex.Price"]
    txt=[]
    paid=[]
    for k in keys:
        sources,proof,a,b=gridpoint(*k,pp[k])
        deps.extend(sources)
        txt.append(proof)
        paid.append((a,b))
    fees=f"Bilayer.Layer.fees{n}" if n%2 else f"(evenFees C0 {n//2})"
    full,proof=unite(paid)
    row=",\n  ".join(f"(({i},{j}),{pp[m,i,j]})" for m,i,j in keys)
    txt.append(f"""def summary{n} := {full}

theorem list{n} : {fees} = [{row}] := by decide +kernel

theorem summary{n}_ok : Charged codes {n} {fees} summary{n} := by
  rw [list{n}]
  exact {proof}""")
    emit(f"Level{n}",deps,"\n\n".join(txt))


def allFees():
    for n in range(6):collect(n)
    emit("Billed",[BASE+f"Level{n}" for n in range(6)],"""
def invoice := mergeSix summary0 summary2 summary4 summary1 summary3 summary5

theorem invoice_ok : Charges codes invoice scoreAt :=
  integral summary0_ok summary2_ok summary4_ok summary1_ok summary3_ok summary5_ok

theorem count : invoice.length = 6 := by decide +kernel""")


def publish():
    u=read()
    labels=[u.global_ids[x] for x in u.local if x in u.global_ids]
    assert u.local[:len(labels)]==[x for x in u.local if x in u.global_ids]
    assert sorted(labels)==labels
    for n in range(6):
        p=terms(f"F{n}")
        assert set(p)<=set(labels)
        body=sliceData(f"basis{n}",labels,[p[k] for k in labels],512)
        emit(f"Basis{n}",["Iris.Mix.Codes","Duplex.Relocate"],body,"open Dots.Atlas (Slice)")
        emit(f"Match{n}",[BASE+"Billed",BASE+f"Basis{n}"],f"""
theorem same{n} : Dots.Atlas.agrees Atlas.Mix.codes 512 basis{n} (some codes)
    (item invoice {n}) := by decide +kernel""")
    args=" ".join(f"basis{n}" for n in range(6))
    same=" ".join(f"same{n}" for n in range(6))
    emit("Identified",[BASE+f"Match{n}" for n in range(6)],f"""
theorem identified :
    Combined Atlas.Mix.codes 512 {args} scoreAt :=
  combine invoice_ok count {same}""")


if __name__=="__main__":
    allFees()
    publish()
