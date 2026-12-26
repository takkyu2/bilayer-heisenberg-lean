module

public import Bilayer.Triplet.Sector

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Diagonal rescaling by the number of triplets -/

def tilt (z : ℝ) : Op R where
  toFun x := ⟨fun k => (z:ℂ)^size k * x k⟩
  map_add' x y := by ext k; simp [mul_add]
  map_smul' a x := by ext k; simp [mul_left_comm]

variable {z : ℝ} {x : Poly R} {i j : R}

omit [DecidableEq R] in
theorem tilt_apply (z : ℝ) (x : Poly R) (k : Key R) :
    tilt z x k = (z:ℂ)^size k * x k := rfl

omit [DecidableEq R] in
@[simp] theorem tilt_vac (z : ℝ) (x : Poly R) : tilt z x 0 = x 0 := by simp [tilt_apply]

omit [DecidableEq R] in
@[simp] theorem tilt_one (z : ℝ) : tilt z (1 : Poly R) = 1 := by
  ext k
  by_cases hk : k = 0 <;> simp [tilt_apply,hk]

omit [DecidableEq R] in
theorem tilt_ket (z : ℝ) (k : Key R) : tilt z (ket k) = ((z:ℂ)^size k) • ket k := by
  ext l
  by_cases h : l = k <;> simp [tilt_apply,h]

omit [DecidableEq R] in
theorem tilt_inv (hz : 0 < z) (x : Poly R) : tilt z⁻¹ (tilt z x) = x := by
  ext k
  rw [tilt_apply,tilt_apply,← mul_assoc,← mul_pow,← Complex.ofReal_mul,
    inv_mul_cancel₀ hz.ne',Complex.ofReal_one,one_pow,one_mul]

omit [DecidableEq R] in
theorem inv_tilt (hz : 0 < z) (x : Poly R) : tilt z (tilt z⁻¹ x) = x := by
  simpa only [inv_inv] using tilt_inv (inv_pos.mpr hz) x

omit [DecidableEq R] in
theorem tilt_injective (hz : 0 < z) : Function.Injective (tilt (R := R) z) :=
  (show Function.LeftInverse (tilt z⁻¹) (tilt (R := R) z) from tilt_inv hz).injective

theorem tilt_hit (z : ℝ) (i : R) (x : Poly R) : tilt z (hit i x) = hit i (tilt z x) := by
  ext k
  simp only [tilt_apply,hit_apply,mul_ite,mul_zero]

theorem tilt_number (z : ℝ) (x : Poly R) : tilt z (number x) = number (tilt z x) := by
  ext k
  simp only [tilt_apply,number_apply,mul_left_comm]

theorem tilt_mul (z : ℝ) (x y : Poly R) : tilt z (x*y) = tilt z x * tilt z y := by
  induction x using induction_on with
  | sum f ih => simp only [sum_mul,map_sum,ih]
  | scale c x ih => rw [smul_mul_assoc,map_smul,ih,map_smul,smul_mul_assoc]
  | basis k =>
    induction y using induction_on with
    | sum f ih => simp only [mul_sum,map_sum,ih]
    | scale c y ih => rw [mul_smul_comm,map_smul,ih,map_smul,mul_smul_comm]
    | basis l =>
      rw [tilt_ket, tilt_ket, smul_mul_assoc, mul_smul_comm, smul_smul,ket_mul]
      by_cases h : Disjoint (occ k) (occ l)
      · simp only [h,↓reduceIte,tilt_ket,size_add h,pow_add]
      · simp only [h,↓reduceIte,map_zero,smul_zero]

def adjusted (z : ℝ) (V : Op R) : Op R :=
  tilt z ∘ₗ V ∘ₗ tilt z⁻¹

omit [DecidableEq R] in
theorem adjusted_eq (z : ℝ) (V : Op R) (x : Poly R) :
    adjusted z V x = tilt z (V (tilt z⁻¹ x)) := rfl

omit [DecidableEq R] in
theorem adjusted_tilt (hz : 0 < z) (V : Op R) (x : Poly R) :
    adjusted z V (tilt z x) = tilt z (V x) := by rw [adjusted_eq,tilt_inv hz]

theorem Equation.tilted {V : Op R} {e : ℂ} {t : ℝ}
    (h : Equation V t x e) (hz : 0 < z) :
    Equation (adjusted z V) t (tilt z x) e := by
  rw [Equation,← tilt_number,adjusted_tilt hz, ← map_smul, ← map_add, h, map_smul]

theorem OnPair.adjust {V : Op R} (h : OnPair i j V) (hz : 0 < z) :
    OnPair i j (adjusted z V) := by
  intro x y hi hj
  rw [adjusted_eq,tilt_mul,h _ _ (by rw [← tilt_hit,hi,map_zero])
    (by rw [← tilt_hit,hj,map_zero]),tilt_mul,inv_tilt hz,adjusted_eq]

def factor (z : ℝ) (a : Color) : ℂ := if a = 0 then 1 else (z:ℂ)

omit [DecidableEq R] in
theorem prod_factor (k : Key R) (z : ℝ) : ∏ i, factor z (k i) = (z:ℂ)^size k := by
  have he (i : R) : factor z (k i) = if k i ≠ 0 then (z:ℂ) else 1 := by simp [factor]
  simp only [he,← prod_filter,prod_const,size,occ]

theorem pair_factor {i j : R} (h : i ≠ j) (k : Key R) (z : ℝ) :
    (z:ℂ)^size k = (factor z (k i) * factor z (k j)) *
      ∏ l ∈ (univ.erase i).erase j, factor z (k l) := by
  rw [← prod_factor,mul_assoc,mul_prod_erase _ (fun i => factor z (k i)) (mem_erase.mpr ⟨h.symm,mem_univ _⟩),
    mul_prod_erase _ (fun i => factor z (k i)) (mem_univ i)]

theorem factor_inv (hz : 0 < z) (a : Color) : factor z⁻¹ a * factor z a = 1 := by
  by_cases ha : a = 0 <;> simp [factor,ha,hz.ne']

theorem pair_ratio (h : i ≠ j) (hz : 0 < z) (k : Key R) (a b : Color) :
    ((z⁻¹ : ℝ) : ℂ)^size k * (z:ℂ)^size (writePair k i j a b) =
      (factor z⁻¹ (k i) * factor z⁻¹ (k j)) * (factor z a * factor z b) := by
  rw [pair_factor h k, pair_factor h (writePair _ _ _ _ _), mul_mul_mul_comm,
    ← prod_mul_distrib]
  have ht : (∏ l ∈ (univ.erase i).erase j,
      factor z⁻¹ (k l) * factor z (writePair k i j a b l)) = 1 := by
    refine prod_eq_one fun l hl => ?_
    rw [writePair,ite_eq_right (mem_erase.mp (mem_erase.mp hl).2).1,
        ite_eq_right (mem_erase.mp hl).1,factor_inv hz]
  rw [ht,mul_one]
  simp [writePair,h.symm]

end Bilayer.Triplet
