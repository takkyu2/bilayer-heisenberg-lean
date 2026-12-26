module

public import Bilayer.Stride.Point

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stride
open Function Translation Spin Corner Paths


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # Direct hops and two-step transfers together -/

variable {v : ℝ} {T : Finset (Rung n)}

def advance (v : ℝ) (i j : Rung n) (Y : BellVec n) :=
  refund v (total (tracePair i j Y)) (total Y)

theorem one_side (hz : 0 < z) (hv : 0 ≤ v) (hv' : v ≤ 1/32) (hy : Lies M Y)
    (hi : i ∈ M) (hj : j ∈ M) (hij : i ≠ j) (ht : T ⊆ links i) :
    total (shiftIn z v i j T M Y - share M i Y) + (T \ M).card * advance v i j Y ≤
      ((links i \ M).card:ℝ) * (total Y / 16) := by
  let F := links i \ M
  let G := T \ M
  let V := fun k => innerPart z i j (deposit z v j k) Y
  have hs : G ⊆ F := fun k hk => Finset.mem_sdiff.mpr
    ⟨ht (Finset.mem_sdiff.mp hk).1,(Finset.mem_sdiff.mp hk).2⟩
  have he : shiftIn z v i j T M Y = ∑ k ∈ F, if k ∈ G then V k else 0 := by
    rw [sum_ite_mem,inter_eq_right.mpr hs,shiftIn,reserve,innerPart,sum_mul]
    rfl
  have hr : ((T \ M).card:ℝ) * advance v i j Y =
      ∑ k ∈ F, if k ∈ G then advance v i j Y else 0 := by
    rw [sum_ite_mem,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul]
  rw [he,hr,share,← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
  refine (add_le_add_left (total_sum _ _) _).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  split_ifs with h
  · exact combined hz hv hv' hy hi hj hij (Finset.mem_sdiff.mp hk).2
  rw [zero_sub,total_neg,add_zero,piece_total]

def savings (v : ℝ) (M : Finset (Rung n)) (Y : BellVec n) (i j : Rung n) : ℝ :=
  if j ∈ M then freeCount (degree M i) * advance v i j Y else 0

theorem local_saving (hn : 0 < n) (hz : 0 < z) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (hy : Lies M Y) (hi : i ∈ M) (hj : j ∈ links i) :
    total (localPart z v M Y i j - (share M i Y + share M i Y)) + savings v M Y i j ≤
      2 * ((links i \ M).card:ℝ) * (total Y/16) := by
  rw [localPart,savings]
  by_cases hj' : j ∈ M
  · rw [ite_eq_left hj',ite_eq_left hj',onInside,add_sub_add_comm]
    refine (add_le_add_left (total_add _ _) _).trans ?_
    have h₁ := one_side hz hv hv' hy hi hj' (link_ne hj) (primary_subset i j)
    have h₂ := one_side hz hv hv' hy hi hj' (link_ne hj) (other_subset i j)
    have hh := mul_le_mul_of_nonneg_right (free_count hn hj' i)
      (show 0 ≤ advance v i j Y from refund_nonneg hv _ _)
    linarith only [h₁,h₂,hh]
  rw [ite_eq_right hj',ite_eq_right hj',zero_sub,total_neg,add_zero]
  exact (total_add _ _).trans (by linarith only [share_total M i Y])

theorem route_price (hn : 0 < n) (hz : 0 < z) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (hy : Lies M Y) (hi : i ∈ M) :
    total (∑ j ∈ links i, route z v M Y i j) +
      freeCount (degree M i) * (∑ j ∈ links i ∩ M, advance v i j Y) ≤
      (4 - degree M i:ℝ) * (total Y/2) := by
  have hs : ∑ j ∈ links i, savings v M Y i j =
      freeCount (degree M i) * (∑ j ∈ links i ∩ M, advance v i j Y) := by
    simp only [savings,sum_ite_mem,mul_sum]
  rw [route_eq hn hz v hy hi,← hs]
  refine (add_le_add_left (total_sum _ _) _).trans ?_
  rw [← sum_add_distrib]
  refine (sum_le_sum fun _ hj => local_saving hn hz hv hv' hy hi hj).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,link_count hn,free_number hn]
  norm_num
  ring

def weight (v : ℝ) (d : ℕ) :=
  (5 + 9/4 * freeCount d) * (Real.sqrt 3 * v/8)

def chargeOff (v : ℝ) (d : ℕ) :=
  (4-(d:ℝ)) * busyCount d * (7*v/32) - (d:ℝ) * freeCount d * (15*v/32)

theorem advance_floor (hv : 0 ≤ v) (M : Finset (Rung n)) (i : Rung n) (Y : BellVec n) :
    v/32 * (9*Real.sqrt 3 * (∑ j ∈ links i ∩ M, total (tracePair i j Y)) -
      (degree M i:ℝ)*(15*total Y)) ≤ ∑ j ∈ links i ∩ M, advance v i j Y := by
  rw [degree,← nsmul_eq_mul,← sum_const,mul_sum,← sum_sub_distrib,mul_sum]
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)

theorem motion (hn : 0 < n) (hz : 0 < z) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (hy : Lies M Y) (hi : i ∈ M) :
    total (∑ j ∈ links i, route z v M Y i j) +
      weight v (degree M i) * (∑ j ∈ links i ∩ M, total (tracePair i j Y)) +
      chargeOff v (degree M i) * total Y ≤ ∑ j ∈ links i, loss v M Y i j := by
  have hr := route_price hn hz hv hv' hy hi
  have hb := mul_le_mul_of_nonneg_left (advance_floor hv M i Y) (degree_aux hn M i)
  simp only [loss,ite_eq_left hi]
  rw [sum_ite,← sdiff_eq_filter,show (links i).filter (· ∈ M) = links i ∩ M by ext; simp,
    sum_const,nsmul_eq_mul,free_number hn]
  simp only [occupiedLoss,vacantLoss,← mul_sum,weight,chargeOff]
  linarith only [hr,hb]

end Bilayer.Triplet.Cluster.Stride
