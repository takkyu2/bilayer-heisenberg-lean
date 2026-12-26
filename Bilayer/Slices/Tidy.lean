module

public import Bilayer.Slices.Criterion

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices
open Function Translation Compact Weighted


/-! # Removing zero rows before using a bounded-depth ordering

The pivot routine returns a permutation even if its recursion stops early.
A trace of two overlapping words may insert many identical zero rows.
Removing them is free and keeps those pivots from blocking other keys.
-/

def tidy (T : Rows) := gathered (T.filter fun e => decide (e.1 ≠ 0))

theorem value_tidy (T : Rows) (n : ℕ) (z : ℝ) :
    value n z (tidy T) = value n z T := by
  rw [tidy,value_gathered]
  induction T with
  | nil => rfl
  | cons e T ih =>
    rw [List.filter_cons,value_cons]
    split
    · rw [value_cons,ih]
    next h => simp only [decide_eq_true_eq,not_not] at h; rw [ih,h]; simp

theorem from_tidy {m : ℕ} {F : ℕ → Rows} {V : Plan}
    (h : ∀ j ≤ m, eqRows (tidy (layerRows j V)) (F j)) : LocalMatch m F V := by
  intro j hj n z
  rw [← (eqRows_iff _ _).mp (h j hj),value_tidy]

end Bilayer.Triplet.Cluster.Diagram.Slices
