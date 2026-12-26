module

public import Bilayer.Dynamic.Transfer

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Rotation covariance with a scalar insertion

Using the real skew matrix R keeps track of the sign of the third
Pauli component. The two vectors in an expectation may be different. -/

def aligned (z : ℂ) (v : Wave P) := Sector 0 v ∧ turn v = z • v

def scalar (i j : Site P) : Op P := X i * X j + T i * T j - R i * R j

theorem scalar_swap {i j : Site P} (h : i ≠ j) :
    scalar i j = perm i j + perm i j - 1 := by
  apply LinearMap.ext
  intro v
  funext σ
  simp only [scalar,LinearMap.sub_apply,LinearMap.add_apply,
    Pi.sub_apply,Pi.add_apply,perm_apply,one_apply_eq_self]
  linear_combination -swap_local h v σ

@[simp] theorem scalar_eq (i : Site P) : scalar i i = 1 + 1 + 1 := by
  simp [scalar]

theorem scalar_comm (i j : Site P) : scalar i j = scalar j i := by
  rw [scalar,scalar,(X_X i j).eq,(T_T i j).eq,(R_R i j).eq]

theorem perm_adj (i j : Site P) (v w : Wave P) :
    prodR (perm i j v) w = prodR v (perm i j w) := by
  have h := dif_adj i j v w
  rw [dif_apply,dif_apply,sub_left,sub_right] at h
  linarith only [h]

theorem scalar_adj (i j : Site P) (v w : Wave P) :
    prodR (scalar i j v) w = prodR v (scalar i j w) := by
  by_cases h : i = j
  · subst j
    simp [scalar_eq,add_right,add_left]
  simp [scalar_swap h,add_right,add_left,sub_left,sub_right,perm_adj]

theorem turn_perm (i j : Site P) (v : Wave P) :
    turn (perm i j v) = perm i j (turn v) := by
  funext σ
  simp only [perm_apply,turn_apply]
  refine Fintype.sum_equiv (pre (Equiv.swap i j)) _ _ fun τ => ?_
  rw [pre_apply]
  congr 1
  exact Fintype.prod_equiv (Equiv.swap i j) _ _ fun k => by simp

variable {z : ℂ} {v u : Wave P}

theorem aligned.perm' (h : aligned z v) (i j : Site P) : aligned z (perm i j v) := by
  constructor
  · intro σ hs
    exact h.1 _ (by rw [charge_perm]; exact hs)
  rw [turn_perm,h.2,map_smul]

theorem aligned.scalar' (h : aligned z v) (i j : Site P) : aligned z (scalar i j v) := by
  by_cases e : i = j
  · subst j
    constructor
    · intro σ hs
      simp only [scalar_eq,LinearMap.add_apply,one_apply_eq_self,Pi.add_apply,h.1 _ hs,add_zero]
    simp only [scalar_eq,LinearMap.add_apply,one_apply_eq_self,turn,Matrix.mulVec_add,smul_add]
    rw [show rot P *ᵥ v = z • v from h.2]
  have ht := h.perm' i j
  constructor
  · intro σ hs
    simp only [scalar_swap e,LinearMap.sub_apply,LinearMap.add_apply,one_apply_eq_self,
      Pi.add_apply,Pi.sub_apply,ht.1 _ hs,h.1 _ hs,add_zero,sub_zero]
  simp only [scalar_swap e,LinearMap.sub_apply,LinearMap.add_apply,one_apply_eq_self,
    turn,Matrix.mulVec_sub,Matrix.mulVec_add,smul_sub,smul_add]
  rw [show rot P *ᵥ v = z • v from h.2,
    show rot P *ᵥ (perm i j v) = z • perm i j v from ht.2]

theorem alignment (hg : 0 ≤ g) {x : Wave (box n g)} (h : Ground (box n g) x) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ aligned z x := by
  obtain ⟨z,hz,he⟩ := box_unique hg h (turn_ground h)
  exact ⟨z,hz,(box_singlet hg h).1,he⟩


theorem skew_equal (hz : ‖z‖ = 1) (hu : aligned z u) (hv : aligned z v)
    (i j : Site P) : prodR (R i u) (R j v) = prodR (X i u) (X j v) := by
  have he : prodR (turn (R i u)) (turn (R j v)) = prodR (R i u) (R j v) := by
    simp only [prodR,turn_pair]
  rw [turn_R,turn_R,scale_both,norm_neg,Complex.norm_I,one_pow,one_mul,
    hu.2,hv.2,map_smul,map_smul,scale_both,hz,one_pow,one_mul] at he
  exact he.symm

theorem skew_equal_toggle (hu : Sector 0 u) (hv : Sector 0 v)
    (i j : Site P) : prodR (R i u) (R j v) = prodR (T i u) (T j v) := by
  by_cases e : i=j
  · subst j
    rw [R_adj,T_adj,← mul_apply_eq_comp,← mul_apply_eq_comp,RR,TT]
    simp [prodR,pairing]
  rw [R_adj,T_adj,← mul_apply_eq_comp,← mul_apply_eq_comp]
  simp only [prodR,pairing,Complex.re_sum,← sum_neg_distrib,mul_apply_eq_comp,
    T_apply,R_apply,toggle_other _ (Ne.symm e)]
  refine sum_congr rfl fun σ _ => ?_
  by_cases hσ : charge σ = 0
  · by_cases he : σ i = σ j
    · have hd : charge (toggle j (toggle i σ)) ≠ 0 := by
        rw [charge_toggle,charge_toggle,hσ,toggle_other _ (Ne.symm e),he]
        cases σ j <;> norm_num [delta]
      simp [hv _ hd]
    revert he; cases σ i <;> cases σ j <;> simp [spin]
  simp [hu _ hσ]

theorem three_axes (hz : ‖z‖ = 1) (hu : aligned z u) (hv : aligned z v) (i j : Site P) :
    3 * prodR u (X i (X j v)) = prodR u (scalar i j v) := by
  have hr := skew_equal hz hu hv i j
  have ht := skew_equal_toggle hu.1 hv.1 i j
  simp only [scalar,LinearMap.sub_apply,LinearMap.add_apply,sub_right,add_right,
    mul_apply_eq_comp]
  rw [R_adj,X_adj] at hr
  rw [R_adj,T_adj] at ht
  linarith only [hr,ht]

end Bilayer.Dynamic
