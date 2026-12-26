module

public import Bilayer.Stride.Account

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stride
open Interior Interior.Side Marker Function


open Translation
variable {n : ℕ} {i j : Rung n} {M : Finset (Rung n)}
variable {C Y T : BellVec n} {z u v A B r b t : ℝ}

open Spin Corner Paths
variable {f : ℕ → ℝ}

def amount (z u v A B : ℝ) (f : ℕ → ℝ) (d : ℕ) :=
  Side.net z u v A B f d - rebateOne v d

theorem net_star (hn : 0 < n) (hz : 0 < z) (hz' : 2*z^2+B ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (ha : 18*stake z v ≤ A) (hb : 0 ≤ B)
    (hy : Lies M Y) (hi : i ∈ M) :
    (∑ j ∈ links i, Interior.charge z u v A B f M Y i j) + total (∑ j ∈ links i, Paths.carry z u v M Y i j) ≤
      amount z u v A B f (degree M i) * total Y + incoming u M Y i - outgoing u M Y i := by
  have hd : ((links i \ M).card : ℝ) = 4 - degree M i := by
    rw [card_sdiff,link_count hn,inter_comm,← degree,Nat.cast_sub (degree_le hn M i)]
    norm_num
  simp only [Interior.charge,hi,true_and,sum_sub_distrib]
  rw [← sum_filter,← sdiff_eq_filter,sum_const,nsmul_eq_mul,hd,amount,Side.net]
  linarith only [combine_star hn hz hz' hu hu' hv hv' ha hb hy hi]

open Adjacent
theorem sections  (hc : Grant z u v A B f C) (hn : 0 < n) (hz : 0 < z) (hz' : 2*z^2+B ≤ 1)
    (hq : 2/9 ≤ q z) (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (ha : 18*stake z v ≤ A) (hb : 0 ≤ B) (hy : Lies M Y) :
    total (column z (raised u) C Y) ≤ ∑ i ∈ M, amount z u v A B f (degree M i) * total Y := by
  let T := Paths.carry z u v M Y
  let F := Interior.charge z u v A B f M Y
  let W := ∑ i, ∑ j ∈ links i, T i j
  have h₁ : total (column z (raised u) C Y - W) ≤ ∑ i, ∑ j ∈ links i, F i j := by
    unfold W
    rw [column,← root_vec hn,← roots hn]
    simp only [LinearMap.sum_apply,← sum_sub_distrib]
    exact (total_sum _ _).trans (sum_le_sum fun i _ => (total_sum _ _).trans
      (sum_le_sum fun a _ => Interior.estimate hc hn hz (by linarith) hq hu hu' hv (link_add i a) hy))
  have h₂ : total W ≤ ∑ i, total (∑ j ∈ links i, T i j) := total_sum _ _
  have h := (total_add (column z (raised u) C Y - W) W).trans (add_le_add h₁ h₂)
  rw [sub_add_cancel] at h
  refine h.trans ?_
  rw [← sum_add_distrib,← sum_subset (subset_univ M) (fun i _ hi =>
    by simp [T,F,Paths.carry,Interior.charge,Corner.move,Corner.fee,Paths.loss,Paths.route,keep,deducted,internal,hi,total_zero])]
  refine (sum_le_sum (fun _ hi => net_star hn hz hz' hu hu' hv hv' ha hb hy hi)).trans_eq ?_
  rw [sum_sub_distrib,sum_add_distrib,transfer,add_sub_cancel_right]

end Bilayer.Triplet.Cluster.Stride
