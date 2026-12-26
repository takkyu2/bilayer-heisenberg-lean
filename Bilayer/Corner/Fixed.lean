module

public import Bilayer.Corner.Root

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Corner
open Function Translation Spin


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # A sharper fixed-support cost -/

theorem fixed_cost (hc : Control z u A B C) (hn : 0 < n) (hz : 0 < z) (hz' : z^2 ≤ 1/2)
    (hq : 2/9 ≤ q z) (hu : 0 ≤ u) (hu' : u ≤ 1/4) (ha : 0 ≤ A) (hb : 0 ≤ B) (hy : Lies M Y) :
    total (column z (raised u) C Y) ≤ ∑ i ∈ M, bound z u A B (degree M i) * total Y := by
  let T := kept z u M Y
  let F := tally z u A B M Y
  let W := ∑ i, ∑ j ∈ links i, T i j
  have h₁ : total (column z (raised u) C Y - W) ≤ ∑ i, ∑ j ∈ links i, F i j := by
    unfold W
    rw [column,← root_vec hn,← roots hn]
    simp only [LinearMap.sum_apply,← sum_sub_distrib]
    exact (total_sum _ _).trans (sum_le_sum fun i _ => (total_sum _ _).trans
      (sum_le_sum fun a _ => without_kept hc hn hz hq hu hu' (link_add i a) hy))
  have h₂ : total W ≤ ∑ i, total (∑ j ∈ links i, T i j) := total_sum _ _
  have h := (total_add (column z (raised u) C Y - W) W).trans (add_le_add h₁ h₂)
  rw [sub_add_cancel] at h
  refine h.trans ?_
  rw [← sum_add_distrib,← sum_subset (subset_univ M) (fun i _ hi =>
    by simp [T,F,kept,tally,move,fee,keep,Spin.toll,hi,total_zero])]
  exact sum_le_sum fun _ hi => root_result hn hz hz' hu hu' ha hb hy hi

end Bilayer.Triplet.Cluster.Corner
