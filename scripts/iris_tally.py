"""Split the first three plane pages, following the atlas layout in takkyu2/square-xxz-lean.

Subtotals carry their exact radix polynomial and their absolute integer cost.
Singlet.paid, merge and stitch verify each saved subtotal in the kernel.
"""
from functools import lru_cache
import re
from scripts.iris import parse
from scripts.iris_balance import terms as proposal
from scripts.iris_receipt import OUT,emit,check_sum


def lead(path,key,k):
    txt=path.read_text()
    head=parse(txt,key+"OutHead")
    first,last=head[k:k+2]
    if first==last:return 0,0,0
    data=parse(re.sub(r"(OutData)Sub(\d+)",r"\1P\2_0",txt),key+"OutData")
    bias=int(txt.split("OutData i) 18)) (Int.ofNat ")[1].split(")")[0])
    total=amount=0
    for j in range(first,last):
        x=data[j]
        assert (x >> 9)&511==k
        y=(x >> 18)-bias
        total+=y<<(128*(x&511))
        amount+=abs(y)
    return total,amount,last-first


def subtotals(side,k,cap=5500):
    names=["Scalar","Vector","Wall","Strip"]
    src=OUT/side
    ops={}
    gains=[]
    for group in names:
        doc=(src/(group+"Form.lean")).read_text()
        for key,op,terms in re.findall(
                r"^def (\w+) := (?:Dots\.Atlas\.)?(forms|join) (.*)$",doc,re.M):
            parts=terms.split()
            assert len(parts)==(3 if op=="forms" else 2)
            ops[key]=op,parts
        gains.append(re.search(r"^def gain"+group+r" := (\w+)$",doc,re.M)[1])
    area="Mix" if side=="Mix" else "Layers.Atlas.Iris."+side
    namespace="Dots.Atlas.Singlet"
    bills=[]
    origin=k if side=="Mix" else k-199

    @lru_cache(None)
    def size(key):
        if key not in ops:return lead(src/(key+".lean"),key,origin)
        op,children=ops[key]
        vs=list(map(size,children))
        return tuple(sum(v[i]*(2 if i<2 and op=="forms" and j==1 else 1)
                         for j,v in enumerate(vs)) for i in range(3))

    def checked(key):
        x,c,n=size(key)
        if n<=cap or key not in ops:
            step=f"{side}K{k}Part{len(bills)}"
            decl=f"p{step}"
            bills.append(step)
            emit("Tally",step,["Duplex.Cache",f"Iris.{side}.Full"],
                 f"""def {decl} : {namespace}.Paid {area}.{key} {origin} :=
  {namespace}.paid ({hex(x)}) {c} (by decide +kernel)""")
            return decl
        op,children=ops[key]
        name="merge" if op=="join" else "stitch"
        return f"({namespace}.{name} "+" ".join(map(checked,children))+")"

    page=proposal(side)
    expected=sum(page[512*origin+i]<<(128*i) for i in range(512))
    assert sum(size(q)[0] for q in gains)==expected
    a,b,c,d=map(checked,gains)
    merge=namespace+".merge"
    proof=f"({merge} ({merge} {a} {b}) ({merge} {c} {d}))"
    revenue=f"{area}.revenue"
    if side!="Mix":
        revenue=f"(liftPlane {revenue})"
        proof=f"shifted {proof}"
    dep=f"{side}K{k}"
    alias="at"+dep
    emit("Tally",dep,bills,f"""def {alias} : {namespace}.Paid {revenue} {k} :=
  {proof}""")
    print(side,k,"active",sum(size(q)[2] for q in gains),"checks",len(bills))
    return "Iris.Tally."+dep,"Tally."+alias


def cached():
    U,V={},{}
    for k in (199,200,201):
        a,x=subtotals("Left",k)
        b,y=subtotals("Right",k)
        c,z=subtotals("Mix",k)
        U[k]=([a],f"first_cached (p:=spread Sheet.Trace.basis0) (z:=Station.left) (r:=residual) {x} (by decide +kernel)")
        args=" ".join(f"({part}:=spread Sheet.Trace.basis{i})" for i,part in enumerate("pqrstu"))
        V[k]=([b,c],f"last_cached {args}\n    (z:=Station.right) (d:=residual) {y} {z} (by decide +kernel)")
    check_sum("Start",U)
    check_sum("End",V)


if __name__=="__main__":cached()
