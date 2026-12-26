module

public import Bilayer.Spin.Root

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Spin
open Function Translation

variable {n : ℕ} {z u A B : ℝ} {i j : Rung n} {M : Finset (Rung n)}
variable {C Y : BellVec n}

/-! # A fixed-support column -/

theorem root_vec (hn : 0 < n) (f : Rung n → Rung n → BellVec n) :
    (∑ i, ∑ a, (f i (i+lattice n a) + f (i+lattice n a) i)) =
    ∑ i, ∑ j ∈ links i, f i j := by
  simp only [sum_links hn,sum_add_distrib]
  congr 1
  rw [sum_comm,sum_comm (f:=fun i a => f i (i - lattice n a))]
  refine sum_congr rfl fun a _ => ?_
  refine Fintype.sum_equiv (Equiv.addRight (lattice n a)) _ _ fun i => ?_
  simp


theorem fixed_tight (hc : Control z u A B C) (hn : 0 < n) (hz : 0 < z) (hz' : z^2 ≤ 1/2)
    (hu : 0 ≤ u) (hu' : u ≤ 1/4) (ha : 0 ≤ A) (hb : 0 ≤ B) (hy : Lies M Y) :
    total (column z (raised u) C Y) ≤ ∑ i ∈ M, tight z u A B (degree M i) * total Y := by
  let T := keep u M Y
  let F := toll z u A B M Y
  let W := ∑ i, ∑ j ∈ links i, T i j
  have h₁ : total (column z (raised u) C Y - W) ≤ ∑ i, ∑ j ∈ links i, F i j := by
    unfold W
    rw [column,← root_vec hn,← roots hn]
    simp only [LinearMap.sum_apply,← sum_sub_distrib]
    exact (total_sum _ _).trans (sum_le_sum fun i _ => (total_sum _ _).trans
      (sum_le_sum fun a _ => without_keep hc hn hz hu hu' (link_add i a) hy))
  have h₂ : total W ≤ ∑ i, total (∑ j ∈ links i, T i j) := total_sum _ _
  have h := (total_add (column z (raised u) C Y - W) W).trans (add_le_add h₁ h₂)
  rw [sub_add_cancel] at h
  refine h.trans ?_
  rw [← sum_add_distrib,← sum_subset (subset_univ M) (fun i _ hi =>
    by simp [T,F,keep,toll,hi,total_zero])]
  exact sum_le_sum fun _ hi => root_toll hn hz hz' hu hu' ha hb hy hi

end Bilayer.Triplet.Cluster.Spin
