import Bilayer.Loops.Sum
import Bilayer.Seventh.Fee.Cost
import Bilayer.Seventh.Points
import Bilayer.LevelFive.Four.Unit

/-! Estimate savings in the marked column when another neighbour is
occupied. Only proposal generation, no declaration is imported from here. -/

open Bilayer.Triplet.Cluster Bilayer.Triplet.Cluster.Diagram
open Compact Weighted Overlap Stamp Slices

namespace AtContact

def clipped (k : ℕ) (s : Units) (V : Plan) : List (ℕ × ℕ) :=
  V.map fun a => (a.deg, grouped s a.deg (a.rows.filter fun e =>
    e.2.all fun r => decide (r.1 ≠ k ∧ r.2 ≠ k)))

def totals (s : Units) (m k : ℕ) (L : Records) (F : ℕ → Rows) (v : List (ℕ × ℕ))
    (A B : List ℕ) : IO Unit := do
  let x := fresh m (xs L)
  let y := fresh m (ys L)
  let z := fresh m (ws L)
  let u := reprice (separate (early k F))
  let P₀ := multiplyPrices (prices s x) (prices s y)
  let W := prices s (cutZ z)
  let D := W ++ P₀.map (fun a => (a.1,s.Q * a.2 / s.P + 1))
  let Hhigh := D.filter fun e => k < e.1
  let leg := prices s (legPlan origin)
  for (bs,J) in [(true,A),(false,B)] do
    for t in 0 :: J do
      let X := clipped (t-1) s (if bs then x else y)
      let Y := clipped (t-1) s (if bs then y else x)
      let Z := clipped (t-1) s z
      let P := multiplyPrices X Y
      let H := clipped (t-1) s u ++ Hhigh
      let parts := [multiplyPrices (X++X++Y) leg, multiplyPrices
        (prices s [seedItem] ++ X ++ Y ++ Z ++ P) Y,
        multiplyPrices (H ++ prices s (reservePlan v) ++ multiplyPrices Y H) leg]
      let sub := parts.map fun T => ((T.filter (fun w => w.1 > 5)).map Prod.snd).sum
      IO.println (s.P,bs,t,sub,sub.sum)

end AtContact

def main : IO Unit := do
  AtContact.totals ⟨70,100,1,239⟩ 6 5 Small6.stock Small6.localData Small6.nearPairs
    [2273,2082,2084] [2209,2146,2148]
  AtContact.totals ⟨68,100,1,239⟩ 7 6 Wide7.stock Wide7.localData Wide7.nearPairs
    [2017,2082,2080] [2209,2146,2144]
