import Bilayer.Stamp.WindUnit
import Bilayer.Stamp.FaceUnit

/-! Optional diagnostics only. This module is never imported by a proof.

For the remainder, cache the prices and discard rows that would otherwise
cause the eager interpreter to construct high-degree tensor products. For
the signed check, only form products of sufficiently low degree. The proofs
in Bilayer.Stamp instead reduce the actual plan in the kernel. -/

open Bilayer.Triplet.Cluster Bilayer.Triplet.Cluster.Diagram
open Compact Weighted Overlap Stamp Slices

namespace StampProposals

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

#eval bothRemainders Small6.nearPairs Small6.stock Small6.localData 4 Face.measure
#eval bothRemainders Wide6.nearPairs Wide6.stock Wide6.localData 5 Wind.measure

def shorten (m : ℕ) (a : Plan) := a.filter (fun t => t.deg ≤ m)
def timesC (m : ℕ) (a b : Plan) : Plan :=
  a.flatMap fun t => (b.filter fun f => t.deg+f.deg ≤ m).map (timesItem t)
def partialPlan (L : Records) (F : ℕ → Rows) (v : List (ℕ × ℕ))
    (m p r : ℕ) (bs : Bool) : Plan :=
  let X := shorten m (fresh 6 (if bs then xs L else ys L))
  let Y := shorten m (fresh 6 (if bs then ys L else xs L))
  let Z := shorten m (fresh 6 (ws L))
  let H := reprice (separate (early m F))
  let C := flipSign X ++ flipSign Y ++ flipSign Z ++ timesC m X Y
  timesC m (inject X) (legPlan r) ++
  timesC m (inject (rotateEnds X)) (legPlan p) ++
  timesC m (inject (rotateEnds Y)) (legPlan r) ++
  flipSign (timesC m (inject ([seedItem] ++ C)) (sent r Y)) ++
  timesC m (inject (H ++ flipSign (reservePlan v) ++ flipSign (timesC m Y H))) (legPlan p)

def tallyC (m : ℕ) (V : Plan) (b : Rates) (s : Weighted.Units) (L K : List ℕ) :=
  let T := prefixRows s V m
  let W := mergeTerms (gathered T)
  let a := reduced s
  let z := saved a m L K W
  (T.length,W.length,checkTerms a m L K W b,priceTerms a m W,L.map z,K.map z)

section
open Small6 Face
#eval tallyC 4 (partialPlan stock localData nearPairs 4 origin right true) coupon measure lo hi
#eval tallyC 4 (partialPlan stock localData nearPairs 4 right origin false) coupon measure hi lo
end

open Wide6 Wind
#eval tallyC 5 (partialPlan stock localData nearPairs 5 origin right true) coupon measure lo hi
#eval tallyC 5 (partialPlan stock localData nearPairs 5 right origin false) coupon measure hi lo

end StampProposals
