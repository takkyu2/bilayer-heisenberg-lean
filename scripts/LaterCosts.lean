import Bilayer.Below.Expense.Base
open Bilayer.Triplet.Cluster Bilayer.Triplet.Cluster.Diagram
open Compact Weighted Slices Stamp Gates Gates.Deep
open Slices.Below

/- Candidate integer charges only. The proof recomputes these from the original schedule. -/
def main (args : List String) : IO Unit := do
  let m := args.head!.toNat!
  let q := remaining 9 m subtotalPlan
  let lhs := due 9 m subtotalPlan
  let raw := gross pre post
  let paid := saving 9 q (productList productFee upGrid downGrid)
  let cap := lhs + raw / unit + totalRound + 1 - paid
  IO.println s!"{q}\n{lhs} {paid} {cap}"
