import Bilayer.Contour.Short.Price
import Bilayer.Loops.Sum
open Bilayer.Triplet.Cluster Bilayer.Triplet.Cluster.Diagram
open Compact Weighted Slices Blend Overlap

/- Estimate the maximum cumulative price. Proofs recompute it with the kernel. -/
def main (args : List String) : IO Unit := do
  let [q,d] := args | throw (IO.userError "expected numerator and denominator")
  let s : Units := ⟨q.toNat!,100,1,d.toNat!⟩
  for j in [0:7] do
    let part := combineRows s Small6.Short.coefficients j
    IO.println (j,part.length,Loops.amount (Stamp.reduced s) j part)
