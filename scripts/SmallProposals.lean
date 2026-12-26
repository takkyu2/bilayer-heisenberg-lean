import Bilayer.Gates.Deep.Pool
import Bilayer.Slices.Small6Base
import Bilayer.Overlap.Response
import Bilayer.Stamp.Actual
open Bilayer.Triplet.Cluster Bilayer.Triplet.Cluster.Diagram
open Compact Weighted Overlap Slices Stamp

open Small6 Gates

def watchPoints : List ℕ := [2272,2081,2083,2208,2145,2147]

def main (args : List String) : IO Unit := do
  let (dst,den) ← match args with
    | [dst] => pure (dst,241)
    | [dst,"239"] => pure (dst,239)
    | [dst,"240"] => pure (dst,240)
    | _ => throw (IO.userError "Expected output directory and optional 239 or 240")
  IO.FS.createDirAll dst
  let K := watchPoints
  let s : Weighted.Units := ⟨70,100,1,den⟩
  let X := fresh 6 (xs stock)
  let Y := fresh 6 (ys stock)
  let Z := fresh 6 (ws stock)
  let H := reprice (separate (early 5 localData))
  let D := cutZ Z
  let U := Gates.listPrice s K X
  let V := Gates.listPrice s K Y
  let W := Gates.listPrice s K Z
  let T := Gates.listPrice s K (H ++ later 5 D)
  let x := prices s X
  let y := prices s Y
  let z := prices s Z
  let h := prices s H
  let d := prices s D
  let checkedSum := Gates.due 6 mask (if den == 239 then
      Gates.Deep.statement s K 5 U V (U++V++W) T x y z h d
    else Gates.statement s 5 U V (U++V++W) T x y z h d)
  IO.println checkedSum
  let body := String.intercalate "\n\n"
    ([("left",U),("rightHand",V),("middle",W),("bottom",T)].map
      (fun (a,b) => s!"def {a} : List Report :=\n  {b}") ++
    [("leftFee",x),("rightFee",y),("middleFee",z),("charges",h),("cuts",d)].map
      (fun (a,b) => s!"def {a} : List Fee :=\n  {b}") ++
    [s!"def rejected : ℕ := {checkedSum}"])
  let text :=
    ("module\n\npublic import Bilayer.Gates.Compute\npublic import Bilayer.Paired.Short.Unit\n\n@[expose] public section\nnoncomputable section\n\nnamespace Bilayer.Triplet.Cluster.Diagram.Slices.Small6.Narrow\nopen Weighted Gates\n\n" ++
      s!"def watchPoints : List ℕ := {K}\n\n" ++ body ++ "\n\nend Bilayer.Triplet.Cluster.Diagram.Slices.Small6.Narrow\n")

  let out := if den == 240 then
    (text.replace "Bilayer.Paired.Short.Unit" "Bilayer.LevelFive.Short.Unit").replace
      "Small6.Narrow" "Small6.Pocket"
    else if den == 239 then
      ((text.replace "Bilayer.Paired.Short.Unit" "Bilayer.Below.Short.Unit").replace
        "Small6.Narrow" "Small6.InnerFour").replace "Gates.Compute" "Gates.Deep.Pool"
    else text
  IO.FS.writeFile (dst ++ "/Costs.lean") out
