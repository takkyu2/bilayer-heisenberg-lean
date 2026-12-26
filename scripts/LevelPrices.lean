import Bilayer.Blend.Price
import Bilayer.Seventh.Points
open Bilayer.Triplet.Cluster Bilayer.Triplet.Cluster.Diagram
open Compact Weighted Slices.Wide7 Overlap Stamp

def fromCentre (s : Units) (L : Plan) : List ℕ :=
  (List.range 8).map fun j => grouped (reduced s) j (Blend.combineRows s (Blend.layers L) j)

def main : IO Unit := do
  let s : Units := ⟨68,100,1,240⟩
  IO.println (sumPlan s (xs [row0]),fromCentre s (xs added.tail),fromCentre s (ws added))
  -- Column/Ends checks the tail separately, without expanding it here.
