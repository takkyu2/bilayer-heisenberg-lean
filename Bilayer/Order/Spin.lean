module

public import Bilayer.Quadratic

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation Response

variable {P : Period} {n : ℕ} {g : ℝ}

/-! # One-spin operators and the exchange energy in a real Pauli basis -/

abbrev Op (P : Period) := Module.End ℂ (Wave P)

def X (i : Site P) : Op P where
  toFun v σ := (spin (σ i) : ℂ) * v σ
  map_add' _ _ := by ext σ; simp [mul_add]
  map_smul' _ _ := by ext σ; simp [mul_left_comm]

def T (i : Site P) : Op P where
  toFun v σ := v (toggle i σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def R (i : Site P) := X i * T i

def avg (v : Wave P) (A : Op P) : ℝ := prodR v (A v)

@[simp] theorem X_apply (i : Site P) (v : Wave P) (σ : Config P) :
    X i v σ = (spin (σ i) : ℂ) * v σ := rfl
@[simp] theorem T_apply (i : Site P) (v : Wave P) (σ : Config P) :
    T i v σ = v (toggle i σ) := rfl
@[simp] theorem R_apply (i : Site P) (v : Wave P) (σ : Config P) :
    R i v σ = (spin (σ i) : ℂ) * v (toggle i σ) := rfl

theorem spin_toggle (i : Site P) (σ : Config P) : spin (toggle i σ i) = -spin (σ i) := by
  rw [toggle_at]; cases σ i <;> simp [spin]

theorem spin_sq (x : Bool) : spin x * spin x = 1 := by cases x <;> norm_num [spin]

@[simp] theorem XX (i : Site P) : X i * X i = 1 := by
  apply LinearMap.ext; intro v; funext σ
  simp only [mul_apply_eq_comp, X_apply,← mul_assoc,← Complex.ofReal_mul,spin_sq,
    Complex.ofReal_one,one_mul,one_apply_eq_self]

@[simp] theorem TT (i : Site P) : T i * T i = 1 := by
  apply LinearMap.ext; intro v; funext σ
  simp

theorem TX (i : Site P) : T i * X i = -(X i * T i) := by
  apply LinearMap.ext; intro v; funext σ
  simp only [mul_apply_eq_comp, T_apply, X_apply, spin_toggle,Complex.ofReal_neg,neg_mul,LinearMap.neg_apply,Pi.neg_apply]

@[simp] theorem RR (i : Site P) : R i * R i = -1 := by
  apply LinearMap.ext; intro v; funext σ
  simp only [mul_apply_eq_comp, R_apply, spin_toggle, toggle_twice, Complex.ofReal_neg, mul_neg,
    ← mul_assoc, ← Complex.ofReal_mul, spin_sq, Complex.ofReal_one, neg_one_mul,
    LinearMap.neg_apply, one_apply_eq_self, Pi.neg_apply]

@[simp] theorem RT (i : Site P) : R i * T i = X i := by erw [R,mul_assoc,TT,mul_one]
@[simp] theorem TR (i : Site P) : T i * R i = - X i := by
  apply LinearMap.ext; intro v; funext σ
  cases he : σ i <;> simp [he,spin]
@[simp] theorem XR (i : Site P) : X i * R i = T i := by erw [R,← mul_assoc,XX,one_mul]
@[simp] theorem RX (i : Site P) : R i * X i = -T i := by
  apply LinearMap.ext; intro v; funext σ
  simp only [mul_apply_eq_comp, R_apply, X_apply, T_apply, spin_toggle, Complex.ofReal_neg, mul_neg,
    ← mul_assoc, ← Complex.ofReal_mul, spin_sq, Complex.ofReal_one, neg_one_mul,
    LinearMap.neg_apply, Pi.neg_apply]

theorem X_X (i j : Site P) : Commute (X i) (X j) := by
  apply LinearMap.ext; intro v; funext σ
  simp only [mul_apply_eq_comp,X_apply,mul_left_comm]

theorem T_T (i j : Site P) : Commute (T i) (T j) := by
  apply LinearMap.ext; intro v; funext σ
  simp [toggle_commute]

theorem X_T {i j : Site P} (h : i ≠ j) : Commute (X i) (T j) := by
  apply LinearMap.ext; intro v; funext σ
  simp [toggle_other _ h]

theorem R_T {i j : Site P} (h : i ≠ j) : Commute (R i) (T j) :=
  (X_T h).mul_left (T_T i j)

theorem X_R {i j : Site P} (h : i ≠ j) : Commute (X i) (R j) :=
  (X_X i j).mul_right (X_T h)

theorem R_R (i j : Site P) : Commute (R i) (R j) := by
  by_cases h : i = j
  · rw [h]
  exact ((X_R (Ne.symm h)).symm).mul_right (R_T h)

theorem X_adj (i : Site P) (v w : Wave P) : prodR (X i v) w = prodR v (X i w) :=
  (diag_symm (fun σ => spin (σ i)) v w).symm

theorem T_adj (i : Site P) (v w : Wave P) : prodR (T i v) w = prodR v (T i w) := by
  simp only [prodR,pairing,T_apply,Complex.re_sum]
  exact Fintype.sum_equiv (toggleEquiv i) _ _ fun σ => by simp [toggleEquiv]

theorem R_adj (i : Site P) (v w : Wave P) : prodR (R i v) w = -prodR v (R i w) := by
  rw [R,mul_apply_eq_comp,X_adj,T_adj,← mul_apply_eq_comp,TX,LinearMap.neg_apply]
  simp [prodR,pairing]

theorem swap_local {i j : Site P} (hs : i ≠ j) (v : Wave P) (σ : Config P) :
    2 * v (σ ∘ Equiv.swap i j) = v σ + (X i * X j) v σ + (T i * T j) v σ -
      (R i * R j) v σ := by
  simp only [mul_apply_eq_comp,X_apply,T_apply,R_apply,toggle_other _ (Ne.symm hs)]
  by_cases he : σ i = σ j
  · rw [show σ ∘ Equiv.swap i j = σ from funext (Equiv.apply_swap_eq_self he), he,
      ← mul_assoc,← mul_assoc, ← Complex.ofReal_mul,spin_sq,Complex.ofReal_one]
    ring
  have ht : σ ∘ Equiv.swap i j = toggle j (toggle i σ) := by
    funext z
    by_cases h : z = i
    · rw [h, Function.comp_apply, Equiv.swap_apply_left, toggle_other _ hs,toggle_at]
      revert he; cases σ i <;> cases σ j <;> simp
    by_cases h' : z = j
    · rw [h', Function.comp_apply,Equiv.swap_apply_right,toggle_at,toggle_other _ (Ne.symm hs)]
      revert he; cases σ i <;> cases σ j <;> simp
    simp [Equiv.swap_apply_of_ne_of_ne h h',toggle,h,h']
  rw [ht]
  revert he; cases σ i <;> cases σ j <;> norm_num [spin] <;> ring

theorem swap_avg (v : Wave P) {i j : Site P} (hs : i ≠ j) :
    2 * swapCost v i j =
      mass v + avg v (X i * X j) + avg v (T i * T j) - avg v (R i * R j) := by
  rw [← prodR_self]
  simp only [avg,prodR,pairing,swapCost,Complex.re_sum,mul_sum,← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun σ _ => ?_
  have he := congrArg (fun z => (conj (v σ) * z).re) (swap_local hs v σ)
  simp only [mul_sub,mul_add,Complex.sub_re,Complex.add_re] at he
  rw [mul_left_comm] at he
  simpa using he

end Bilayer.Order
