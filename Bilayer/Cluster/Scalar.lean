module

public import Bilayer.Triplet.Contact

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Hilbert norm on the triplet colour indices -/

def form (x y : Poly R) : ℂ := ∑ k, conj (x k) * y k

def amp (x : Poly R) : ℝ := Real.sqrt (∑ k, ‖x k‖^2)

variable {x y : Poly R}

theorem form_self (x : Poly R) : form x x = (amp x : ℂ)^2 := by
  rw [form, ← Complex.ofReal_pow, amp, Real.sq_sqrt (by positivity),Complex.ofReal_sum]
  exact sum_congr rfl fun k _ => by rw [Complex.conj_mul', Complex.ofReal_pow]

theorem form_comm (x y : Poly R) : form x y = conj (form y x) := by
  simp [form, mul_comm]

theorem form_sum_left {ι : Type*} (s : Finset ι) (f : ι → Poly R) (x : Poly R) :
    form (∑ i ∈ s, f i) x = ∑ i ∈ s, form (f i) x := by
  simp only [form, sum_apply, map_sum, sum_mul]
  rw [sum_comm]

theorem form_sum_right {ι : Type*} (s : Finset ι) (f : ι → Poly R) (x : Poly R) :
    form x (∑ i ∈ s, f i) = ∑ i ∈ s, form x (f i) := by
  simp only [form, sum_apply, mul_sum]
  rw [sum_comm]

theorem form_smul_left (a : ℂ) (x y : Poly R) : form (a • x) y = conj a * form x y := by
  simp [form, mul_sum, mul_assoc]

theorem form_smul_right (a : ℂ) (x y : Poly R) : form x (a • y) = a * form x y := by
  simp [form, mul_sum, mul_left_comm]

theorem form_erase (x : Poly R) (k : Key R) : form (ket k) x = x k := by
  simp [form, ite_mul]

theorem form_ket (k l : Key R) : form (ket k) (ket l) = if k = l then 1 else 0 := by
  rw [form_erase, ket_apply]

theorem amp_nonneg (x : Poly R) : 0 ≤ amp x := Real.sqrt_nonneg _

theorem amp_sq (x : Poly R) : amp x ^ 2 = ∑ k, ‖x k‖^2 :=
  Real.sq_sqrt (by positivity)

theorem amp_sq_eq (x : Poly R) : amp x ^ 2 = (form x x).re := by rw [form_self,← Complex.ofReal_pow,Complex.ofReal_re]

@[simp] theorem amp_zero : amp (0 : Poly R) = 0 := by simp [amp]

theorem amp_eq_zero : amp x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; exact amp_zero⟩
  ext k
  have h₁ := single_le_sum (f := fun k => ‖x k‖^2) (fun _ _ => by positivity) (mem_univ k)
  rw [← amp_sq,h,zero_pow (by decide)] at h₁
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (x k)])

theorem amp_smul (c : ℂ) (x : Poly R) : amp (c • x) = ‖c‖ * amp x := by
  simp only [amp, smul_apply, norm_mul, mul_pow, ← mul_sum, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

theorem amp_add (x y : Poly R) : amp (x+y) ≤ amp x + amp y := by
  have h : (∑ k, ‖x k‖ * ‖y k‖) ≤ amp x * amp y := by
    exact Real.sum_mul_le_sqrt_mul_sqrt _ (fun k => ‖x k‖) (fun k => ‖y k‖)
  have hs : amp (x+y)^2 ≤ amp x ^ 2 + 2 * (∑ k, ‖x k‖ * ‖y k‖) + amp y ^ 2 := by
    rw [amp_sq,amp_sq,amp_sq,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [add_apply]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans_eq (by ring)
  nlinarith [amp_nonneg x,amp_nonneg y]

theorem amp_ket (k : Key R) : amp (ket k) = 1 := by
  have h := amp_sq_eq (ket k)
  rw [form_ket,ite_eq_left rfl,Complex.one_re] at h
  nlinarith [amp_nonneg (ket k)]

end Bilayer.Triplet.Cluster
