import Bilayer.Seventh.BoxFour.Unit

/-! Optional diagnostics only. This module is never imported by a proof.

For the remainder, cache the prices and discard rows that would otherwise
cause the eager interpreter to construct high-degree tensor products. For
the signed check, only form products of sufficiently low degree. The proofs
in Bilayer.Stamp instead reduce the actual plan in the kernel. -/

open Bilayer.Triplet.Cluster Bilayer.Triplet.Cluster.Diagram
open Compact Weighted Overlap Stamp Slices

namespace FourBoxProposals

def zeroRows (s : Weighted.Units) (V : Plan) : Plan :=
  V.map fun a =>
    let k := a.price s
    ⟨a.deg,[],fun _ => k⟩

def bothRemainders (v : List (ℕ × ℕ)) (L : Records) (F : ℕ → Rows) (n : ℕ) (s : Weighted.Units) :=
  let X := zeroRows s (fresh 6 (xs L))
  let Y := zeroRows s (fresh 6 (ys L))
  let Z := fresh 6 (ws L)
  let H := zeroRows s (tracePlan 5 F (rawLoss X Y Z))
  let w := zeroRows s Z
  let price := fun i j a b => sumPlan s (later n (stencil i j v a b w H))
  (price origin right X Y, price right origin Y X)

#eval bothRemainders Small6.nearPairs Small6.stock Small6.localData 4 FourBox.measure
end FourBoxProposals
