module

public import Bilayer.Corner.Bonus

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Corner
open Function Translation Spin


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # Combining spin correlations and corner cancellations -/

def bound (z u A B : ℝ) (d : ℕ) :=
  Spin.tight z u A B d - rebate u d * Real.sqrt ((d:ℝ)*(d+2))

theorem price (hz : 0 < z) (hz' : z^2 ≤ 1/2) (hu : 0 ≤ u)
    (ha : 0 ≤ A) (hb : 0 ≤ B) {d : ℕ} (hd : d ≤ 4) :
    1/2 ≤ closePrice z u A B d - rebate u d := by
  have h : 0 ≤ (4:ℝ)-d := sub_nonneg.mpr (by exact_mod_cast hd)
  have hs := stake_nonneg hz hu
  have he := inner_refund hz u (4-d)
  have h₀ : rebate u d ≤ (4-d:ℝ)*(Real.sqrt 3 * u / 8) := by
    unfold rebate unitCost
    refine mul_le_mul (max_le (by linarith) h) ?_ (by positivity) h
    nlinarith only [mul_nonneg (Real.sqrt_nonneg 3) hu]
  rw [← he] at h₀
  apply le_sub_iff_add_le.mpr
  apply le_trans (add_le_add le_rfl h₀)
  unfold closePrice loadPair
  field_simp
  nlinarith [sq_nonneg (room z u A d),show (4-d:ℝ)*stake z u + A = room z u A d from rfl]

theorem root_result (hn : 0 < n) (hz : 0 < z) (hz' : z^2 ≤ 1/2)
    (hu : 0 ≤ u) (hu' : u ≤ 1/4) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hy : Lies M Y) (hi : i ∈ M) :
    (∑ j ∈ links i, tally z u A B M Y i j) + total (∑ j ∈ links i, kept z u M Y i j) ≤
      bound z u A B (degree M i) * total Y := by
  have hm := root_move hn hz hu hy hi
  unfold tally kept
  rw [sum_sub_distrib,sum_add_distrib]
  refine (add_le_add le_rfl (total_add _ _)).trans ?_
  suffices h : (∑ j ∈ links i, Spin.toll z u A B M Y i j) + total (∑ j ∈ links i, keep u M Y i j) -
      rebate u (degree M i) * (∑ j ∈ links i ∩ M, total (tracePair i j Y)) ≤
        bound z u A B (degree M i) * total Y by linarith only [h,hm]
  have he : (links i \ M).card = 4 - degree M i := by
    rw [card_sdiff,link_count hn,inter_comm,degree]
  have hd : ((links i \ M).card : ℝ) = 4 - degree M i := by
    rw [he,Nat.cast_sub (degree_le hn M i)]
    norm_num
  have hne : i ∉ links i ∩ M := fun h => link_ne (mem_inter.mp h).1 rfl
  have hstar := joint_star hu hu' (price hz hz' hu ha hb (degree_le hn M i))
    hne (degree_le hn M i) hy hi inter_subset_right
  simp only [Spin.toll,keep,ite_eq_left hi]
  rw [sum_ite,← sum_filter,show {x ∈ links i | x ∈ M} = links i ∩ M by ext; simp,← sdiff_eq_filter]
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  rw [show #(links i ∩ M) = degree M i from rfl,hd,bound,Spin.tight]
  change total _ + _ * _ ≤ (↑(degree M i)*Spin.shift + rootTerm u (degree M i) +
    _ * Real.sqrt ((degree M i:ℝ)*(degree M i+2))) * _ at hstar
  linarith only [hstar]

end Bilayer.Triplet.Cluster.Corner
