module

public import Bilayer.Paths.Root

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Spin Corner


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # Estimate on a fixed support -/

variable {v : ℝ}

theorem fixed_estimate (hc : Refined z u v A B C) (hn : 0 < n) (hz : 0 < z) (hz' : z^2 ≤ 1/2)
    (hq : 2/9 ≤ q z) (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (ha : 18*stake z v ≤ A) (hb : 0 ≤ B) (hy : Lies M Y) :
    total (column z (raised u) C Y) ≤ ∑ i ∈ M, reduced z u v A B (degree M i) * total Y := by
  let T := carry z u v M Y
  let F := billRest z u v A B M Y
  let W := ∑ i, ∑ j ∈ links i, T i j
  have h₁ : total (column z (raised u) C Y - W) ≤ ∑ i, ∑ j ∈ links i, F i j := by
    unfold W
    rw [column,← root_vec hn,← roots hn]
    simp only [LinearMap.sum_apply,← sum_sub_distrib]
    exact (total_sum _ _).trans (sum_le_sum fun i _ => (total_sum _ _).trans
      (sum_le_sum fun a _ => remaining hc hn hz hq hu hu' hv (link_add i a) hy))
  have h₂ : total W ≤ ∑ i, total (∑ j ∈ links i, T i j) := total_sum _ _
  have h := (total_add (column z (raised u) C Y - W) W).trans (add_le_add h₁ h₂)
  rw [sub_add_cancel] at h
  refine h.trans ?_
  rw [← sum_add_distrib,← sum_subset (subset_univ M) (fun i _ hi =>
    by simp [T,F,carry,billRest,Corner.move,Corner.fee,loss,route,keep,Spin.toll,hi,total_zero])]
  exact sum_le_sum fun _ hi => new_root hn hz hz' hu hu' hv hv' ha hb hy hi

end Bilayer.Triplet.Cluster.Paths
