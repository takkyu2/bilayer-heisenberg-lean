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

theorem pull_shift (e : Equiv.Perm R) (i j : R) (x : Poly R) :
    pull e (shift i j x) = shift (e i) (e j) (pull e x) := by
  unfold shift
  rw [pull_comp,pull_comp]
  apply congrArg (fun ρ => pull ρ x)
  ext a
  by_cases h : a = i
  · simp [h]
  by_cases k : a = j
  · simp [k]
  simp [Equiv.swap_apply_def,h,k]

omit [Fintype R] in
theorem pull_slice (e : Equiv.Perm R) (i : R) (a : Color) (x : Poly R) :
    pull e (slice i a x) = slice (e i) a (pull e x) := by
  ext k
  have he : update (changeKey e k) i a = changeKey e (update k (e i) a) := by
    funext b
    by_cases h : b = i <;> simp [h,key_at]
  simp only [pull_apply,slice_apply,he,key_at]

theorem pull_lift (e : Equiv.Perm R) (x : Poly R) :
    pull (Equiv.optionCongr e) (Marker.lift x) = Marker.lift (pull e x) := by
  ext k
  simp only [pull_apply,Marker.lift_apply,key_at]
  rfl

theorem pull_transfer (e : Equiv.Perm R) (i : R) (x : Poly R) :
    pull (Equiv.optionCongr e) (transfer i x) = transfer (e i) (pull e x) := by
  change pull _ (shift (some i) none (Marker.lift x)) = _
  rw [pull_shift,pull_lift]
  rfl

theorem pull_trace (e : Equiv.Perm R) (i j : R) (x : Poly R) (z : ℝ) :
    pull e (Diagram.trace z i j x) = Diagram.trace z (e i) (e j) (pull e x) := by
  simp only [Diagram.trace,LinearMap.smul_apply,trace_eq,map_smul,map_sum,pull_slice]

theorem pull_invoice (hz : 0 < z) (e : Equiv.Perm R) (u : ℝ) (i j : R) (x : Poly R) :
    pull (Equiv.optionCongr e) (Marker.invoice z u i j x) =
      Marker.invoice z u (e i) (e j) (pull e x) := by
  simp only [Marker.invoice_eq,symbol,leg,pull_transfer,pull_lift,pull_shift,pull_trace,
    map_add,map_sub,pull_mul,pull_cord hz,map_smul,pull_one,away_eq,pull_hit]
  rfl
end Bilayer.Triplet.Cluster.Stamp
