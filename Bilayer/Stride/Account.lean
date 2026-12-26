module

public import Bilayer.Stride.Motion
public import Bilayer.Interior.Side.Column

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stride
open Interior Interior.Side Adjacent Function Translation Spin Corner Paths


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u v A B r b t : ℝ}


def rebateOne (v : ℝ) (d : ℕ) := if d = 1 then 15*v/64 else 0

theorem saved {d : ℕ} (hd : d = 1) (v : ℝ) :
    gain v d * Real.sqrt ((d:ℝ)*(d+2)) + feeDrop v d + rebateOne v d =
    weight v d * Real.sqrt ((d:ℝ)*(d+2)) + chargeOff v d := by
  have h₃ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  norm_num [hd,gain,weight,freeCount,feeDrop,chargeOff,rebateOne]
  linarith only [congrArg (fun t : ℝ => v*t) h₃]

theorem enough (hz : 0 < z) (hz' : 2*z^2+B ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 18*stake z v ≤ A) (hb : 0 ≤ B) {d : ℕ} (hd₁ : d = 1) :
    1/2 ≤ boundary z u A B d - adjust u d - weight v d := by
  have hd : d ≤ 4 := by omega
  have h : 0 ≤ (4:ℝ)-d := sub_nonneg.mpr (by exact_mod_cast hd)
  have hs := stake_nonneg hz hu
  have he := inner_refund hz u (4-d)
  have h₀ : adjust u d ≤ (4-d:ℝ)*(Real.sqrt 3 * u / 8) := by
    have hw := mul_nonneg (Real.sqrt_nonneg 3) hu
    interval_cases d <;> norm_num [adjust,available,received,extra,max_def] <;> linarith only [hw]
  rw [← he] at h₀
  have hg : weight v d ≤ A*(1/(2*z^2)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right ha (by positivity))
    rw [inner_refund hz v 18,weight]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    norm_num [hd₁,freeCount]
  apply le_sub_iff_add_le.mpr
  apply le_sub_iff_add_le.mpr
  apply le_trans (add_le_add (add_le_add le_rfl hg) h₀)
  have hpay : -B ≤ (if 2 ≤ d then -B else B) := by split <;> linarith
  unfold boundary press
  field_simp
  nlinarith [sq_nonneg (room z u A d),show (4-d:ℝ)*stake z u + A = room z u A d from rfl]

theorem combine_star (hn : 0 < n) (hz : 0 < z) (hz' : 2*z^2+B ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (ha : 18*stake z v ≤ A) (hb : 0 ≤ B)
    (hy : Lies M Y) (hi : i ∈ M) :
    (∑ j ∈ links i, deducted z u v A B M Y i j) + total (∑ j ∈ links i, Paths.carry z u v M Y i j) ≤
      (gross z u v A B (degree M i) - rebateOne v (degree M i)) * total Y + incoming u M Y i - outgoing u M Y i := by
  by_cases hd₁ : degree M i = 1
  swap
  · simpa [rebateOne,hd₁] using (Side.combine hn hz hz' hu hu' hv hv' ha hb hy hi)
  have hm := redistribution hn hz hu hy hi
  have hp := motion hn hz hv hv' hy hi
  unfold deducted Paths.carry
  simp only [sum_sub_distrib,sum_add_distrib]
  refine (add_le_add le_rfl ((total_add _ _).trans (add_le_add (total_add _ _) le_rfl))).trans ?_
  suffices h : (∑ j ∈ links i, internal z u A B M Y i j) + total (∑ j ∈ links i, keep u M Y i j) -
      (adjust u (degree M i) + weight v (degree M i)) *
        (∑ j ∈ links i ∩ M, total (tracePair i j Y)) ≤
        (Corner.bound z u A B (degree M i) - (weight v (degree M i) + adjust u (degree M i) - rebate u (degree M i)) *
          Real.sqrt ((degree M i:ℝ)*(degree M i+2)) -
          (4-(degree M i:ℝ))*freeGain z u A B (degree M i) -
          (closePrice z u A B (degree M i)-boundary z u A B (degree M i))*
            Real.sqrt ((degree M i:ℝ)*(degree M i+2))) * total Y by
    unfold gross expense Paths.reduced
    linarith only [h,hm,hp,congrArg (fun t : ℝ => t*total Y) (saved hd₁ v)]
  have he : (links i \ M).card = 4 - degree M i := by
    rw [card_sdiff,link_count hn,inter_comm,degree]
  have hd : ((links i \ M).card : ℝ) = 4 - degree M i := by
    rw [he,Nat.cast_sub (degree_le hn M i)]
    norm_num
  have hne : i ∉ links i ∩ M := fun h => link_ne (mem_inter.mp h).1 rfl
  have hstar := joint_star hu hu' (enough hz hz' hu hv ha hb hd₁)
    hne (degree_le hn M i) hy hi inter_subset_right
  simp only [internal,keep,ite_eq_left hi]
  rw [sum_ite,← sum_filter,show {x ∈ links i | x ∈ M} = links i ∩ M by ext; simp,← sdiff_eq_filter]
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  rw [show #(links i ∩ M) = degree M i from rfl,hd,Corner.bound,Spin.tight]
  change total _ + _ * _ ≤ (↑(degree M i)*Spin.shift + rootTerm u (degree M i) +
    _ * Real.sqrt ((degree M i:ℝ)*(degree M i+2))) * _ at hstar
  linarith only [hstar]

end Bilayer.Triplet.Cluster.Stride
