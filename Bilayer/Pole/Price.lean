module

public import Bilayer.Dynamic.Modes

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel

variable {n : ℕ} {g : ℝ} {u : Wave (box n g)} {l : ℝ}
variable {U : Basis (box n g)} {E : Config (box n g) → ℝ}
variable {f : Site (box n g) → ℝ}
set_option maxHeartbeats 500000

/-- The zero energy eigenspace has no intensity in any mode with positive Laplacian. -/
theorem no_zero (hu : Ground (box n g) u) (hf : ∀ i, lap f i = l*f i)
    (hl : 0 < l) (he : excitation _ u = diagIn U E)
    {j : Config (box n g)} (hj : E j = 0) :
    ‖coordinate U (wave f u) j‖^2 = 0 := by
  let m := ‖coordinate U (wave f u) j‖^2
  let c := 2/l * (∑ i, f i^2)
  by_contra h
  have hm : m ≠ 0 := h
  have htest := test hu hf hl U he (fun i => if j = i then (c+1)/m else 0)
  have hz (i : Config (box n g)) :
      E i * ((if j = i then (c+1)/m else 0)*(if j = i then (c+1)/m else 0)) = 0 := by
    split
    · rename_i hji
      rw [← hji,hj,zero_mul]
    rw [mul_zero,mul_zero]
  simp only [hz,zero_mul,sum_const_zero,zero_add] at htest
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,
    ↓reduceIte] at htest
  change 2*((c+1)/m*m) ≤ c at htest
  rw [div_mul_cancel₀ _ hm] at htest
  have hc : 0 ≤ c := by unfold c; positivity
  linarith only [hc,htest]

def raw (U : Basis (box n g)) (E : Config (box n g) → ℝ)
    (v : Wave (box n g)) (F : ℝ → ℝ) :=
  ∑ i, F (E i) * ‖coordinate U v i‖^2

theorem inv_first (hu : Ground (box n g) u) (hf : ∀ i, lap f i = l*f i)
    (hl : 0 < l) (he : excitation _ u = diagIn U E) :
    raw U E (wave f u) (fun t => t⁻¹) ≤ 2/l * (∑ i, f i^2) := by
  have htest := test hu hf hl U he (fun i => (E i)⁻¹)
  have hI (t : ℝ) : t * (t⁻¹*t⁻¹) = t⁻¹ := by
    by_cases ht : t = 0
    · simp [ht]
    rw [← mul_assoc,mul_inv_cancel₀ ht,one_mul]
  simp only [hI] at htest
  rw [two_mul] at htest
  exact (add_le_add_iff_left _).mp htest

/-- A mode inequality is allowed a nonzero value at zero energy.
Only its product with positive energy is compared with the inverse price. -/
theorem raw_price (hu : Ground (box n g) u) (hf : ∀ i, lap f i = l*f i)
    (hl : 0 < l) (he : excitation _ u = diagIn U E) (ht : ∀ i, 0 ≤ E i)
    {F : ℝ → ℝ} {A : ℝ} (ha : 0 ≤ A) (h : ∀ x : ℝ, 0 < x → F x*x ≤ A) :
    raw U E (wave f u) F ≤ A*(2/l * (∑ i, f i^2)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv_first hu hf hl he) ha)
  rw [raw,raw,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases (ht i).eq_or_lt with h₀|hi
  · rw [no_zero hu hf hl he h₀.symm,mul_zero,mul_zero,mul_zero]
  rw [← mul_assoc,← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hi).mpr (h _ hi)) (sq_nonneg _)

end Bilayer.Pole
