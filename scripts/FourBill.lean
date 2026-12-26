import Bilayer.Below.Short.Costs
open Bilayer.Triplet.Cluster Bilayer.Triplet.Cluster.Diagram
open Compact Weighted Overlap Slices Stamp Small6 Gates Gates.Deep
open Slices.Small6.InnerFour

/- Candidate rate after charging one rounding unit per product. -/
def main : IO Unit := do
  let U := Gates.Deep.upper watchPoints left rightHand (left++rightHand++middle)
  let V := Gates.Deep.lower units watchPoints 5 left rightHand bottom
  let p := front units 5 left rightHand leftFee rightFee middleFee charges cuts
  let q := remaining 6 mask p
  let x := due 6 mask p
  let y := gross (Gates.collect (flat U)) (Gates.collect (flat V))
  let r := (flat U).length * (flat V).length
  let z := saving 6 q (productList productFee U V)
  IO.println (q,x,y,r,z,x+y/unit+r+1-z)
