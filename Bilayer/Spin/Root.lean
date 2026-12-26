module

public import Bilayer.Spin.Toll

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Spin
open Function Translation

variable {n : ℕ} {z u A B : ℝ} {i j : Rung n} {M : Finset (Rung n)}
variable {C Y : BellVec n}

/-! # Summing at one occupied rung -/

theorem without_keep (hc : Control z u A B C)
    (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hj : j ∈ links i)
    (hy : Lies M Y) :
    total (bill z (raised u) i j (jet i j C) Y - (keep u M Y i j + keep u M Y j i)) ≤
      toll z u A B M Y i j + toll z u A B M Y j i := by
  have he : bill z (raised u) i j (jet i j C) Y = bill z (raised u) i j (trimmed M i j C) Y :=
    bill_prune hz (link_ne hj) (by simp) (by simp)
      (fun _ hk => hy.filled (mem_erase.mp (mem_erase.mp hk).2).2) _ _
  rw [he]
  by_cases hi : i ∈ M
  · by_cases hj' : j ∈ M
    · simpa only [keep,ite_eq_left hi,ite_eq_left hj'] using both_toll hc hn hz hu hj hy hi hj'
    simp only [keep,ite_eq_left hi,ite_eq_right hj',add_zero,sub_zero]
    rw [show toll z u A B M Y j i = 0 by simp [toll,hj'],add_zero]
    exact one_toll hc hn hz hu hu' hj hy hi hj'
  by_cases hj' : j ∈ M
  · simp only [keep,ite_eq_left hj',ite_eq_right hi,add_zero,sub_zero]
    rw [show toll z u A B M Y i j = 0 by simp [toll,hi],zero_add,bill_swap (link_ne hj),trimmed_swap]
    exact one_toll hc hn hz hu hu' (link_symm hj) hy hj' hi
  simp only [keep,toll,ite_eq_right hi,ite_eq_right hj',add_zero,sub_zero,bill_eq,
    (pair_local hz i j).fluct_vanish (hy.clear hi) (hy.clear hj') _,
    show hit i Y = 0 from hy.clear hi,show hit j Y = 0 from hy.clear hj',
    smul_zero,sub_zero,total_zero,le_refl]

theorem price_ge (hz : 0 < z) (hz' : z^2 ≤ 1/2) (hu : 0 ≤ u) (ha : 0 ≤ A) (hb : 0 ≤ B)
    {d : ℕ} (hd : d ≤ 4) : 1/2 ≤ closePrice z u A B d := by
  have h : 0 ≤ (4:ℝ)-d := sub_nonneg.mpr (by exact_mod_cast hd)
  have he := stake_nonneg hz hu
  have h' : 0 ≤ room z u A d := add_nonneg (mul_nonneg h he) ha
  unfold closePrice loadPair
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem root_toll (hn : 0 < n) (hz : 0 < z) (hz' : z^2 ≤ 1/2)
    (hu : 0 ≤ u) (hu' : u ≤ 1/4) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hy : Lies M Y) (hi : i ∈ M) :
    (∑ j ∈ links i, toll z u A B M Y i j) + total (∑ j ∈ links i, keep u M Y i j) ≤
      tight z u A B (degree M i) * total Y := by
  have he : (links i \ M).card = 4 - degree M i := by
    rw [card_sdiff,link_count hn,inter_comm,degree]
  have hd : ((links i \ M).card : ℝ) = 4 - degree M i := by
    rw [he,Nat.cast_sub (degree_le hn M i)]
    norm_num
  have hne : i ∉ links i ∩ M := fun h => link_ne (mem_inter.mp h).1 rfl
  have hstar := joint_star hu hu' (price_ge hz hz' hu ha hb (degree_le hn M i))
    hne (degree_le hn M i) hy hi inter_subset_right
  simp only [toll,keep,ite_eq_left hi]
  rw [sum_ite,← sum_filter,show {x ∈ links i | x ∈ M} = links i ∩ M by ext; simp,← sdiff_eq_filter]
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  rw [show #(links i ∩ M) = degree M i from rfl,hd,tight]
  change total _ + _ * _ ≤ (↑(degree M i)*shift + rootTerm u (degree M i) +
    _ * Real.sqrt ((degree M i:ℝ)*(degree M i+2))) * _ at hstar
  linarith only [hstar]

end Bilayer.Triplet.Cluster.Spin
