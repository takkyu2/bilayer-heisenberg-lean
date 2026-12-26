module

public import Bilayer.Stamp.Actual

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


variable {R : Type} [Fintype R] [DecidableEq R]
variable {α : Cell → R} {V : Plan} {s : Weighted.Units} {z u t : ℝ}

theorem pull_amountAt (hz : 0 < z) (e : Equiv.Perm R) (α : Cell → R) (T : Rows) :
    pull e (amountAt α z T) = amountAt (e ∘ α) z T := by
  induction T with
  | nil => exact map_zero _
  | cons a T ih =>
    rw [amountAt_cons,amountAt_cons,map_add,map_smul,ih,net,pull_weave hz]; rfl

theorem pull_dot (hz : 0 < z) (e : Equiv.Perm R) (α : Cell → R) (t : ℝ) (a : Item) :
    pull e (dot α z t a) = dot (e ∘ α) z t a := by
  rw [dot,dot,map_smul,pull_amountAt hz]

theorem ValidAt.reindex (h : ValidAt s α z t V) (hz : 0 < z) (e : Equiv.Perm R) :
    ValidAt s (e ∘ α) z t V := by
  intro a ha
  rw [← pull_dot hz,total_pull]
  exact h a ha

theorem pull_readAt (hz : 0 < z) (e : Equiv.Perm R) (α : Cell → R) (t : ℝ) (V : Plan) :
    pull e (readAt α z t V) = readAt (e ∘ α) z t V := by
  induction V with
  | nil => exact map_zero _
  | cons a V ih =>
    change pull _ (dot _ _ _ _ + readAt _ _ _ _) = dot _ _ _ _ + readAt _ _ _ _
    rw [map_add,pull_dot hz,ih]
end Bilayer.Triplet.Cluster.Stamp
