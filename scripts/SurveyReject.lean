import Bilayer.Below.Expense.Base
open Bilayer.Triplet.Cluster.Diagram
open Slices.Below Gates

/- Only for deciding which additional coefficients to bound jointly. -/
def main : IO Unit := do
  let P := Gates.Deep.statement gateUnits watchPoints 6 left rightHand
    (left ++ rightHand ++ middle) bottom leftFee rightFee middleFee charges cuts
  for (d,v) in P do IO.println s!"{d} {v}"
