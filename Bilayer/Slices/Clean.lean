module

public import Bilayer.Slices.Tidy

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices
open Function Translation Compact Weighted


/-! # Drop zero coefficients after transport, before ordering the final rows

In a product with the seed, a zero trace can leave a nonempty word of
coefficient zero. Dropping it after transport preserves all move codes.
-/

def cleanShift (c : Chart) (h : List ℕ) (T : Rows) :=
  group ((route c (keep T) (h.flatMap (digits 128))).filter fun e => decide (e.1 ≠ 0))

theorem value_filter_zero (T : Rows) (n : ℕ) (z : ℝ) :
    value n z (T.filter fun e => decide (e.1 ≠ 0)) = value n z T := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    rw [List.filter_cons,value_cons]
    split
    · rw [value_cons,ih]
    next h => simp only [decide_eq_true_eq,not_not] at h; rw [ih,h]; simp

theorem clean_leaf {c : Chart} {B : List Rows} {T : Rows} (h : List ℕ)
    (he : eqRows (cleanShift c h B.flatten) T) : Represents c B T := by
  rw [← (eqRows_iff _ _).mp he]
  intro n hc hs z hz
  rw [cleanShift,value_group,value_filter_zero,route_eq hc hs hz,keep_eq]

end Bilayer.Triplet.Cluster.Diagram.Slices
