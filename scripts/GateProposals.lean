import Bilayer.Gates.Deep.Pool
import Bilayer.Seventh.Points
import Bilayer.Seventh.Expense.All
open Bilayer.Triplet.Cluster Bilayer.Triplet.Cluster.Diagram
open Compact Weighted Overlap Slices Stamp

open Wide7 Gates Gates.Deep

def watchPoints : List ℕ := [2016,2081,2079,2208,2145,2143]

def main (args : List String) : IO Unit := do
  let (dst,den) ← match args with
    | [dst] => pure (dst,241)
    | [dst,"239"] => pure (dst,239)
    | [dst,"240"] => pure (dst,240)
    | _ => throw (IO.userError "Expected output directory and optional 239 or 240")
  IO.FS.createDirAll dst
  let K := watchPoints
  let s : Weighted.Units := ⟨68,100,1,den⟩
  let X := fresh 7 (xs stock)
  let Y := fresh 7 (ys stock)
  let Z := fresh 7 (ws stock)
  let H := reprice (separate (early 6 localData))
  let D := cutZ Z
  let U := Gates.listPrice s K X
  let V := Gates.listPrice s K Y
  let W := Gates.listPrice s K Z
  let T := Gates.listPrice s K (H ++ later 6 D)
  let x := prices s X
  let y := prices s Y
  let z := prices s Z
  let h := prices s H
  let d := prices s D
  let l := Gates.Deep.upper K U V (U++V++W)
  let r := Gates.Deep.lower s K 6 U V T
  let p := front s 6 U V x y z h d
  let q := remaining 7 mask p
  let lhs := due 7 mask p
  let pre := Gates.collect (Deep.flat l)
  let post := Gates.collect (Deep.flat r)
  let raw := gross pre post
  let round := (flat l).length * (flat r).length
  let paid := saving 7 q (productList productFee l r)
  let cap := lhs + raw / unit + round + 1 - paid
  IO.println (lhs,round,raw,paid,cap)
  let body := String.intercalate "\n\n"
    ([("left",U),("rightHand",V),("middle",W),("bottom",T)].map
      (fun (a,b) => s!"def {a} : List Report :=\n  {b}") ++
    [("leftFee",x),("rightFee",y),("middleFee",z),("charges",h),("cuts",d)].map
      (fun (a,b) => s!"def {a} : List Fee :=\n  {b}") ++
    [("pre",pre),("post",post)].map
      (fun (a,b) => s!"def {a} : List Ticket :=\n  {b}") ++
    [("maskAfter",q),("ordinary",lhs),("totalRound",round),("retained",paid),("cap",cap)].map
      (fun (a,b) => s!"def {a} : ℕ := {b}"))
  let text :=
    ("module\n\npublic import Bilayer.Gates.Deep.Pool\npublic import Bilayer.Seventh.Points\n\n@[expose] public section\nnoncomputable section\n\nnamespace Bilayer.Triplet.Cluster.Diagram.Slices.Paired\nopen Weighted Gates Gates.Deep\n\n" ++
      s!"def watchPoints : List ℕ := {K}\n\n" ++ body ++ "\n\nend Bilayer.Triplet.Cluster.Diagram.Slices.Paired\n")
  IO.FS.writeFile (dst ++ "/Costs.lean") (if den == 240 then
    text.replace "Slices.Paired" "Slices.LevelFive"
    else if den == 239 then text.replace "Slices.Paired" "Slices.Below" else text)
