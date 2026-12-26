module

public import Bilayer.Order.Peak
public import Bilayer.Order.Radius

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Resolution
open Translation Response Bilayer.Order

variable {n : ℕ} {g : ℝ} {u : Wave (box n g)} {F : Finset Cell}

/-! # Parseval for finite sets of distinct residues -/

theorem square (x : ℂ) : ((‖x‖^2:ℝ) : ℂ) = x * conj x := by
  rw [Complex.mul_conj,Complex.sq_norm]

theorem expand {I : Type} (T : Finset I) (r : I → Rung n) (f : I → ℂ) (k : Rung n) :
    ((‖∑ x ∈ T, f x * charC k (r x)‖^2:ℝ) : ℂ) =
      ∑ x ∈ T, ∑ y ∈ T, f x * conj (f y) * charC k (r x - r y) := by
  simp only [square,map_sum,map_mul,sum_mul_sum,charC_sub]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm ..

theorem parseval {I : Type} (T : Finset I) (r : I → Rung n) (f : I → ℂ)
    (hr : Set.InjOn r T) :
    (∑ k, ‖∑ x ∈ T, f x * charC k (r x)‖^2) =
      Fintype.card (Rung n) * ∑ x ∈ T, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,expand]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  simp only [← mul_sum,sum_charC,sub_eq_zero]
  rw [sum_eq_single_of_mem x hx,ite_eq_left rfl,square,mul_comm]
  intro y hy h
  rw [ite_eq_right (mt (hr hx hy) (Ne.symm h)),mul_zero]

def fourier (f : Rung n → ℝ) (k : Rung n) := ∑ r, (f r : ℂ) * charC k r

def mask (n : ℕ) (F : Finset Cell) (k : Rung n) :=
  ‖∑ x ∈ F, charC k (- wrap n x)‖^2

theorem mask_le (n : ℕ) (F : Finset Cell) (k : Rung n) :
    mask n F k ≤ (F.card:ℝ)^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact (norm_sum_le _ _).trans_eq (by simp [charC_norm])

theorem mask_sum (h : Set.InjOn (wrap n) F) :
    ∑ k, mask n F k = Fintype.card (Rung n) * (F.card:ℝ) := by
  simpa [mask] using parseval F (fun x => -wrap n x) (fun _ => 1)
    (fun _ hx _ hy e => h hx hy (neg_injective e))

end Bilayer.Resolution
