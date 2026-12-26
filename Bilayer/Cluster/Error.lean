module

public import Bilayer.Cluster.Offsite

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

open Translation

variable {n : ℕ} {z u A B : ℝ} {i j : Rung n} {M : Finset (Rung n)}

/-! # A volume-independent residual for the reference pair -/

def pairError (z u : ℝ) :=
  let p := stake z u
  let s := 3*p
  s + 6*(817/1000)*p^2 + (289/500+credit u)*s^2 +
    loadPair s s p * dropPair z s s 0

theorem pairError_nonneg (hz : 0 < z) (hu : 0 ≤ u) : 0 ≤ pairError z u := by
  have hq := q_pos hz
  have hp := stake_nonneg hz hu
  simp only [pairError,loadPair,dropPair,credit]; positivity

theorem defect_le (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hj : j ∈ links i) :
    total (stripVac (defect z u i j)) ≤ pairError z u := by
  let x := onBond z u i j
  let p := stake z u
  let s := 3*p
  have h := link_ne hj
  have hx : x 0 = 1 := jet_vac _ _ _
  have ha : total (single i j x) ≤ s := onBond_weight hn hz hu hj
  have hb : total (single j i x) ≤ s := by
    rw [show x = onBond z u j i from onBond_swap _ _ _ _]
    exact onBond_weight hn hz hu (link_symm hj)
  have hc : total (joint i j x) ≤ p := by
    rw [show x = onBond z u i j from rfl,onBond_joint hn hz u hj,total_neg,deposit_total hz hu h]
  have hd : total (joint i j x + deposit z u i j) ≤ 0 := by
    rw [show x = onBond z u i j from rfl,onBond_joint hn hz u hj,neg_add_cancel,total_zero]
  have hS := (total_nonneg _).trans ha
  have hP := (total_nonneg _).trans hc
  have h₁ := hop_price hn hz hu hj
  have h₂ := hop_price hn hz hu (link_symm hj)
  dsimp only at h₁ h₂
  have he : localInverse j i x = localInverse i j x := by
    rw [inverse_pair j i x,inverse_pair i j x,reverseDouble,reverseDouble,
      joint_symm hx j i,mul_comm (single j i x)]
    abel
  rw [onBond_swap z u j i,he,pair_swap h.symm] at h₂
  have h₃ := (match_prod hz h (single_filled i j x) (single_clear i j x)
    (onBond_iso z u i j) (single_clear j i x) (single_filled j i x)).2.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hb (total_nonneg _) (by positivity))
  have h₄ := (total_mul _ _).trans (mul_le_mul (inverse_bound ha hb hc)
    (balance_le hz h ha hb hd (onBond_iso z u i j)) (total_nonneg _) (by unfold loadPair; positivity))
  have h₅ : total ((credit u:ℂ) • (single i j x * single j i x)) ≤ credit u * (s*s) := by
    have hf : 0 ≤ credit u := by unfold credit; positivity
    rw [total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hf]
    exact mul_le_mul_of_nonneg_left ((total_mul _ _).trans (mul_le_mul ha hb (total_nonneg _) hS)) hf
  rw [defect_eq hn hz u hj,map_sub,map_smul,stripVac_one,smul_zero,sub_zero]
  refine (total_strip _).trans ((total_sub _ _).trans ?_)
  refine (add_le_add ((total_add _ _).trans (add_le_add ((total_add _ _).trans
    (add_le_add ((total_add _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)) h₅).trans_eq ?_
  dsimp [pairError,s,p]
  ring

theorem reference_error (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) {g : ℝ}
    (he : (g - 1/2 + (7/2)*credit u)*u = 1) :
    total (residual g z (refPair z u n)) ≤ (Fintype.card (Rung n) : ℝ) * (2*pairError z u) := by
  rw [residual_eq n hz he]
  simp only [map_sum]
  refine (total_sum _ _).trans ?_
  have h₁ (i : Rung n) : total (∑ a : Bool, stripVac (defect z u i (i+lattice n a))) ≤
      2 * pairError z u := by
    refine (total_sum _ _).trans ((sum_le_sum (fun a _ => defect_le hn hz hu (link_add i a))).trans_eq ?_)
    rw [sum_const,card_univ,nsmul_eq_mul]
    norm_num
  exact (sum_le_sum fun i _ => h₁ i).trans_eq (by rw [sum_const,nsmul_eq_mul,card_univ])

end Bilayer.Triplet.Cluster
