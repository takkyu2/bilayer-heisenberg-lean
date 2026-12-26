module

public import Bilayer.Interior.Side.Rate

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Interior.Side
open Adjacent Function Translation Spin Corner Paths


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u v A B r b t : ℝ}

theorem combine (hn : 0 < n) (hz : 0 < z) (hz' : 2*z^2+B ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (ha : 18*stake z v ≤ A) (hb : 0 ≤ B)
    (hy : Lies M Y) (hi : i ∈ M) :
    (∑ j ∈ links i, deducted z u v A B M Y i j) + total (∑ j ∈ links i, Paths.carry z u v M Y i j) ≤
      gross z u v A B (degree M i) * total Y + incoming u M Y i - outgoing u M Y i := by
  have hm := redistribution hn hz hu hy hi
  have hp := movement hn hz hv hv' hy hi
  unfold deducted Paths.carry
  simp only [sum_sub_distrib,sum_add_distrib]
  refine (add_le_add le_rfl ((total_add _ _).trans (add_le_add (total_add _ _) le_rfl))).trans ?_
  suffices h : (∑ j ∈ links i, internal z u A B M Y i j) + total (∑ j ∈ links i, keep u M Y i j) -
      (adjust u (degree M i) + gain v (degree M i)) *
        (∑ j ∈ links i ∩ M, total (tracePair i j Y)) ≤
        (Corner.bound z u A B (degree M i) - (gain v (degree M i) + adjust u (degree M i) - rebate u (degree M i)) *
          Real.sqrt ((degree M i:ℝ)*(degree M i+2)) -
          (4-(degree M i:ℝ))*freeGain z u A B (degree M i) -
          (closePrice z u A B (degree M i)-boundary z u A B (degree M i))*
            Real.sqrt ((degree M i:ℝ)*(degree M i+2))) * total Y by
    unfold gross expense Paths.reduced
    linarith only [h,hm,hp]
  have he : (links i \ M).card = 4 - degree M i := by
    rw [card_sdiff,link_count hn,inter_comm,degree]
  have hd : ((links i \ M).card : ℝ) = 4 - degree M i := by
    rw [he,Nat.cast_sub (degree_le hn M i)]
    norm_num
  have hne : i ∉ links i ∩ M := fun h => link_ne (mem_inter.mp h).1 rfl
  have hstar := joint_star hu hu' (Side.left hz hz' hu hv ha hb (degree_le hn M i))
    hne (degree_le hn M i) hy hi inter_subset_right
  simp only [internal,keep,ite_eq_left hi]
  rw [sum_ite,← sum_filter,show {x ∈ links i | x ∈ M} = links i ∩ M by ext; simp,← sdiff_eq_filter]
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  rw [show #(links i ∩ M) = degree M i from rfl,hd,Corner.bound,Spin.tight]
  change total _ + _ * _ ≤ (↑(degree M i)*Spin.shift + rootTerm u (degree M i) +
    _ * Real.sqrt ((degree M i:ℝ)*(degree M i+2))) * _ at hstar
  linarith only [hstar]

end Bilayer.Triplet.Cluster.Interior.Side
