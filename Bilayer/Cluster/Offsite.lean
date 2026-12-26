module

public import Bilayer.Cluster.Diagonal

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

open Translation

variable {n : ℕ} {z u A B : ℝ} {i j : Rung n} {M : Finset (Rung n)}

/-! # Two of the three remaining bonds in the hopping term must differ -/

theorem pair_blocked (hz : 0 < z) (u : ℝ) (hj : j ∈ links i)
    {k : Rung n} (hk : k ∈ (links i).erase j) :
    deposit z u i k * pairOp z i j (deposit z u i k) = 0 := by
  have h := link_ne (mem_erase.mp hk).2
  have he : Filled k (deposit z u i k) := by rw [Filled,deposit,map_smul,(seed_bounds hz h).2.1]
  rw [filled_omit he,pair_away hz (link_ne hj) h.symm (mem_erase.mp hk).1,away_eq,he,sub_self,
    map_zero,mul_zero]

theorem deposit_face (hz : 0 < z) (u : ℝ) (hj : j ∈ links i)
    {k : Rung n} (hk : k ∈ (links i).erase j) :
    Filled i (deposit z u i k) ∧ Clear j (deposit z u i k) := by
  have h := link_ne (mem_erase.mp hk).2
  exact ⟨by rw [Filled,deposit,map_smul,(seed_bounds hz h).1],
    by rw [Clear,deposit,map_smul,hit_seed hz h,
      ite_eq_right (not_or.mpr ⟨(link_ne hj).symm, Ne.symm (mem_erase.mp hk).1⟩),smul_zero]⟩

theorem cross_bonds (hz : 0 < z) (hu : 0 ≤ u) (hj : j ∈ links i)
    {k l : Rung n} (hk : k ∈ (links i).erase j) (hl : l ∈ (links i).erase j) :
    total (deposit z u i k * pairOp z i j (deposit z u i l) +
      pairOp z i j (deposit z u i k) * deposit z u i l) ≤
      if l = k then 0 else (817/1000) * stake z u ^ 2 := by
  by_cases e : l = k
  · subst l
    rw [mul_comm (pairOp _ _ _ _),pair_blocked hz u hj hk,zero_add,total_zero,ite_eq_left rfl]
  obtain ⟨hi₁,hj₁⟩ := deposit_face hz u hj hk
  obtain ⟨hi₂,hj₂⟩ := deposit_face hz u hj hl
  have h := link_ne (mem_erase.mp hk).2
  have he := joint_hop hz (link_ne hj) hi₁ hj₁ hi₂ hj₂ (iso_deposit z u h)
  rw [deposit_total hz hu h,deposit_total hz hu (link_ne (mem_erase.mp hl).2)] at he
  rw [ite_eq_right e,sq,← mul_assoc]; exact he

set_option maxHeartbeats 500000 in
theorem paired_hop (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hj : j ∈ links i) :
    let X := single i j (onBond z u i j)
    total (X * pairOp z i j X) ≤ 3 * (817/1000) * stake z u ^ 2 := by
  let D := (links i).erase j
  let X := single i j (onBond z u i j)
  let V := pairOp z i j
  let f := fun k => deposit z u i k
  have hm : D.card = 3 := by unfold D; rw [card_erase_of_mem hj,link_count hn]
  have he : (2:ℂ) • (X * V X) = ∑ k ∈ D, ∑ l ∈ D, (f k * V (f l) + V (f k) * f l) := by
    have ex := onBond_single hn hz u hj
    change X = -(∑ k ∈ D, f k) at ex
    rw [two_smul,ex,map_neg,neg_mul_neg]
    simp only [sum_add_distrib,← mul_sum,← map_sum,← sum_mul]
    rw [mul_comm (V _)]
  have hb : total ((2:ℂ) • (X * V X)) ≤ 3 * (2 * ((817/1000) * stake z u ^ 2)) := by
    rw [he]
    refine (total_sum _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ D, 2 * ((817/1000) * stake z u ^ 2) := by
        refine sum_le_sum fun k hk => (total_sum _ _).trans ?_
        refine (sum_le_sum (fun l hl => cross_bonds hz hu hj hk hl)).trans_eq ?_
        rw [← add_sum_erase _ _ hk, ite_eq_left rfl,zero_add]
        rw [sum_congr rfl fun l hl => ite_eq_right (mem_erase.mp hl).1, sum_const,
          card_erase_of_mem hk,hm,nsmul_eq_mul]
        norm_num
      _ = _ := by rw [sum_const,hm,nsmul_eq_mul]; norm_num
  rw [total_smul,Complex.norm_ofNat] at hb
  change total (X * V X) ≤ _
  linarith only [hb]

theorem hop_price (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hj : j ∈ links i) :
    let x := onBond z u i j
    total (localInverse i j x * pairOp z i j (single i j x)) ≤
      (3 * stake z u)/2 + 3 * (817/1000) * stake z u ^ 2 := by
  let x := onBond z u i j
  obtain ⟨_,hl,he⟩ := pair_singleL hz (link_ne hj) (single_filled i j x) (single_clear i j x)
  dsimp only
  rw [inverse_right hl]
  exact (total_sub _ _).trans (add_le_add (he.trans ((mul_le_mul_of_nonneg_left
    (onBond_weight hn hz hu hj) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring))) (paired_hop hn hz hu hj))

end Bilayer.Triplet.Cluster
