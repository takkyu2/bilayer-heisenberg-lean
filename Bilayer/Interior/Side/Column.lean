module

public import Bilayer.Interior.Side.Star

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Interior.Side
open Marker Function Translation Spin Corner Paths


variable {f : ℕ → ℝ}
variable {n : ℕ} {i j k : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u v A B r b t : ℝ}

theorem column_bound  (hc : Grant z u v A B f C) (hn : 0 < n) (hz : 0 < z) (hz' : 2*z^2+B ≤ 1)
    (hq : 2/9 ≤ q z) (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (ha : 18*stake z v ≤ A) (hb : 0 ≤ B) (hy : Lies M Y) :
    total (column z (raised u) C Y) ≤ ∑ i ∈ M, net z u v A B f (degree M i) * total Y := by
  let T := Paths.carry z u v M Y
  let F := charge z u v A B f M Y
  let W := ∑ i, ∑ j ∈ links i, T i j
  have h₁ : total (column z (raised u) C Y - W) ≤ ∑ i, ∑ j ∈ links i, F i j := by
    unfold W
    rw [column,← root_vec hn,← roots hn]
    simp only [LinearMap.sum_apply,← sum_sub_distrib]
    exact (total_sum _ _).trans (sum_le_sum fun i _ => (total_sum _ _).trans
      (sum_le_sum fun a _ => estimate hc hn hz (by linarith) hq hu hu' hv (link_add i a) hy))
  have h₂ : total W ≤ ∑ i, total (∑ j ∈ links i, T i j) := total_sum _ _
  have h := (total_add (column z (raised u) C Y - W) W).trans (add_le_add h₁ h₂)
  rw [sub_add_cancel] at h
  refine h.trans ?_
  rw [← sum_add_distrib,← sum_subset (subset_univ M) (fun i _ hi =>
    by simp [T,F,Paths.carry,charge,Corner.move,Corner.fee,Paths.loss,Paths.route,keep,deducted,internal,hi,total_zero])]
  refine (sum_le_sum (fun _ hi => net_star hn hz hz' hu hu' hv hv' ha hb hy hi)).trans_eq ?_
  rw [sum_sub_distrib,sum_add_distrib,transfer,add_sub_cancel_right]

end Bilayer.Triplet.Cluster.Interior.Side
