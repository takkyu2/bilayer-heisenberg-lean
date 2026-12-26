module

public import Bilayer.Tight.Toll

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function Translation

variable {n : ℕ} {z u A B : ℝ} {i j : Rung n} {M : Finset (Rung n)}
variable {C Y : BellVec n}

/-! # A column bound for the new rates -/

theorem Control.toll_le (hc : Control z u A B C)
    (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hu' : u ≤ 1) (hj : j ∈ links i)
    (hy : Lies M Y) :
    total (bill z u i j (jet i j C) Y) ≤ toll z u A B M Y i j + toll z u A B M Y j i := by
  have he : bill z u i j (jet i j C) Y = bill z u i j (trimmed M i j C) Y :=
    bill_prune hz (link_ne hj) (by simp) (by simp)
      (fun _ hk => hy.filled (mem_erase.mp (mem_erase.mp hk).2).2) _ _
  rw [he]
  by_cases hi : i ∈ M
  · by_cases hj' : j ∈ M
    · exact hc.both_toll hn hz hu hu' hj hy hi hj'
    rw [show toll z u A B M Y j i = 0 by simp [toll,hj'],add_zero]
    exact hc.one_toll hn hz hu hu' hj hy hi hj'
  by_cases hj' : j ∈ M
  · rw [show toll z u A B M Y i j = 0 by simp [toll,hi],zero_add,bill_swap (link_ne hj),trimmed_swap]
    exact hc.one_toll hn hz hu hu' (link_symm hj) hy hj' hi
  simp only [toll,ite_eq_right hi,ite_eq_right hj',add_zero,bill_eq,
    (pair_local hz i j).fluct_vanish (hy.clear hi) (hy.clear hj') _,
    show hit i Y = 0 from hy.clear hi,show hit j Y = 0 from hy.clear hj',
    smul_zero,sub_zero,total_zero,le_refl]

theorem closePrice_nonnegative (hz : 0 < z) (hu : 0 ≤ u) (ha : 0 ≤ A) (hb : 0 ≤ B)
    {d : ℕ} (hd : d ≤ 4) : 0 ≤ closePrice z u A B d := by
  have h : 0 ≤ (4:ℝ)-d := sub_nonneg.mpr (by exact_mod_cast hd)
  have he := stake_nonneg hz hu
  unfold closePrice loadPair room
  positivity

theorem root_toll (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hu' : u ≤ 1) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hy : Lies M Y) (hi : i ∈ M) :
    ∑ j ∈ links i, toll z u A B M Y i j ≤ tight z u A B (degree M i) * total Y := by
  have he : (links i \ M).card = 4 - degree M i := by
    rw [card_sdiff,link_count hn,inter_comm,degree]
  have hd : ((links i \ M).card : ℝ) = 4 - degree M i := by
    rw [he,Nat.cast_sub (degree_le hn M i)]
    norm_num
  have htr := mul_le_mul_of_nonneg_left (total_traces hy i)
    (closePrice_nonnegative hz hu ha hb (degree_le hn M i))
  have hsc := mul_le_mul_of_nonneg_left (total_scatters hy hi) (portion_le hu')
  simp only [toll,ite_eq_left hi]
  rw [sum_ite,show {x ∈ links i | x ∈ M} = links i ∩ M by ext; simp,← sdiff_eq_filter]
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  rw [show #(links i ∩ M) = degree M i from rfl,hd,tight]
  linarith only [htr,hsc]

theorem Control.fixed_tight (hc : Control z u A B C) (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hy : Lies M Y) :
    total (column z u C Y) ≤ ∑ i ∈ M, tight z u A B (degree M i) * total Y := by
  simp only [column,LinearMap.sum_apply]
  refine (total_sum _ _).trans ?_
  refine le_trans (b := ∑ i, ∑ a : Bool, (toll z u A B M Y i (i+lattice n a) +
    toll z u A B M Y (i+lattice n a) i)) ?_ ?_
  · exact sum_le_sum fun i _ => (total_sum _ _).trans
      (sum_le_sum fun a _ => hc.toll_le hn hz hu hu' (link_add i a) hy)
  rw [roots hn (toll z u A B M Y),← sum_subset (subset_univ M) (fun i _ hi => by simp [toll,hi])]
  exact sum_le_sum fun _ hi => root_toll hn hz hu hu' ha hb hy hi

end Bilayer.Triplet.Cluster
