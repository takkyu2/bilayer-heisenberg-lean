import Bilayer.Seventh.Points

/-! Optional price diagnostics only. The proof of the bound reduces each
original plan in the kernel, independently of these row-free versions. -/

open Bilayer.Triplet.Cluster Bilayer.Triplet.Cluster.Diagram
open Compact Weighted Overlap Stamp Slices

namespace SeventhProposals

def zeroRows (s : Weighted.Units) (V : Plan) : Plan :=
  V.map fun a =>
    let k := a.price s
    ⟨a.deg,[],fun _ => k⟩

def bothRemainders (v : List (ℕ × ℕ)) (L : Records) (F : ℕ → Rows) (n : ℕ) (s : Weighted.Units) :=
  let X := zeroRows s (fresh 7 (xs L))
  let Y := zeroRows s (fresh 7 (ys L))
  let Z := fresh 7 (ws L)
  let H := zeroRows s (tracePlan 6 F (rawLoss X Y Z))
  let w := zeroRows s Z
  let price := fun i j a b => sumPlan s (later n (stencil i j v a b w H))
  (price origin right X Y, price right origin Y X)

#eval bothRemainders Wide7.nearPairs Wide7.stock Wide7.localData 5 Long.measure

end SeventhProposals
