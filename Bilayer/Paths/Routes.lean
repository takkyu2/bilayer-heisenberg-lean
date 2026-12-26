module

public import Bilayer.Paths.Side

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Spin Corner


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # Cost at a root with five selected paths per occupied neighbour -/

variable {v : ℝ}

def onInside (z v : ℝ) (M : Finset (Rung n)) (Y : BellVec n) (i j : Rung n) :=
  shiftIn z v i j (first i j) M Y + shiftIn z v i j (second i j) M Y

def localPart (z v : ℝ) (M : Finset (Rung n)) (Y : BellVec n) (i j : Rung n) :=
  if j ∈ M then onInside z v M Y i j else 0

def saving (v : ℝ) (M : Finset (Rung n)) (Y : BellVec n) (i j : Rung n) : ℝ :=
  if j ∈ M then freeCount (degree M i) * benefit v i j Y else 0

theorem local_bound (hn : 0 < n) (hz : 0 < z) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (hy : Lies M Y) (hi : i ∈ M) (hj : j ∈ links i) :
    total (localPart z v M Y i j - (share M i Y + share M i Y)) + saving v M Y i j ≤
      2 * ((links i \ M).card:ℝ) * (total Y/16) := by
  rw [localPart,saving]
  by_cases hj' : j ∈ M
  · rw [ite_eq_left hj',ite_eq_left hj',onInside,add_sub_add_comm]
    refine (add_le_add_left (total_add _ _) _).trans ?_
    have h₁ := single_side hz hv hv' hy hi hj' (link_ne hj) (primary_subset i j)
    have h₂ := single_side hz hv hv' hy hi hj' (link_ne hj) (other_subset i j)
    have hh := mul_le_mul_of_nonneg_right (free_count hn hj' i)
      (show 0 ≤ benefit v i j Y from bonus_nonneg hv _ _)
    linarith only [h₁,h₂,hh]
  rw [ite_eq_right hj',ite_eq_right hj',zero_sub,total_neg,add_zero]
  exact (total_add _ _).trans (by linarith only [share_total M i Y])

def route (z v : ℝ) (M : Finset (Rung n)) (Y : BellVec n) (i j : Rung n) :=
  if i ∈ M then
    if j ∈ M then onInside z v M Y i j else pairOp z i j Y
  else 0

theorem route_eq (hn : 0 < n) (hz : 0 < z) (v : ℝ) (hy : Lies M Y) (hi : i ∈ M) :
    ∑ j ∈ links i, route z v M Y i j =
      ∑ j ∈ links i, (localPart z v M Y i j - (share M i Y + share M i Y)) := by
  simp only [route,ite_eq_left hi,localPart,sum_sub_distrib,sum_const,link_count hn]
  conv_lhs => rw [sum_ite]
  rw [← sum_filter,← sdiff_eq_filter,sub_eq_add_neg]
  congr 1
  unfold share
  rw [← sum_add_distrib,Finset.smul_sum,← sum_neg_distrib]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨hl,hm⟩ := Finset.mem_sdiff.mp hk
  rw [pair_move hz (link_ne hl) (hy.filled hi) (hy.clear hm),LinearMap.smul_apply,
    piece,← add_smul,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,← neg_smul]
  norm_num

theorem route_cost (hn : 0 < n) (hz : 0 < z) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (hy : Lies M Y) (hi : i ∈ M) :
    total (∑ j ∈ links i, route z v M Y i j) +
      freeCount (degree M i) * (∑ j ∈ links i ∩ M, benefit v i j Y) ≤
      (4 - degree M i:ℝ) * (total Y/2) := by
  have hs : ∑ j ∈ links i, saving v M Y i j =
      freeCount (degree M i) * (∑ j ∈ links i ∩ M, benefit v i j Y) := by
    simp only [saving,sum_ite_mem,mul_sum]
  rw [route_eq hn hz v hy hi,← hs]
  refine (add_le_add_left (total_sum _ _) _).trans ?_
  rw [← sum_add_distrib]
  refine (sum_le_sum fun _ hj => local_bound hn hz hv hv' hy hi hj).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,link_count hn,free_number hn]
  norm_num
  ring

end Bilayer.Triplet.Cluster.Paths
