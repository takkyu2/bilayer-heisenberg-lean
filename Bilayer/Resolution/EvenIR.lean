module

public import Bilayer.Resolution.Symmetric

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Resolution
open Translation Response Bilayer.Order

variable {n : ℕ} {g : ℝ} {u : Wave (box n g)} {F : Finset Cell}


/-! # The even-mode pole has a strictly positive denominator at positive coupling -/

theorem even_IR (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (k : Rung n) :
    (1-gamma k+g/2) * intensity u (evenMode k)^2 ≤ 1 := by
  have hf := infrared hn hg hu (evenMode k)
  have ht : zeta (evenMode k) = gamma k := by
    simp [zeta,parityM,evenMode,sublatticeSign,gamma_corner]
  have hp : parityM (evenMode k) = -1 := rfl
  rw [lambda,ht,hp] at hf
  have hγ := abs_le.mp (gamma_bound k)
  have h₁ := mul_le_mul_of_nonneg_left (plane_upper hu.1)
    (show 0 ≤ 4+4*gamma k by linarith)
  have h₃ : intensity u (evenMode k) ≤ 2*structureF u (evenMode k) := by
    rw [structureF]
    linarith [intensity_nn u (flipM (evenMode k))]
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (intensity_nn _ _) h₃ 2)
    (show 0 ≤ 1-gamma k+g/2 by linarith)
  linarith

theorem even_bound (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    {k : Rung n} (hk : k ≠ 0) :
    intensity u (evenMode k) ≤ pole (gamma k) := by
  have ht := sub_pos.mpr (gamma_lt hk)
  rw [pole,← one_div,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,Real.sq_sqrt ht.le]
  linarith [even_IR hn hg hu k,mul_nonneg hg (sq_nonneg (intensity u (evenMode k)))]

theorem even_zero (hn : 0 < n) (hg : 0 < g) (hu : Ground (box n g) u) :
    intensity u (evenMode 0) ≤ (Real.sqrt (g/2))⁻¹ := by
  have h := even_IR hn hg.le hu 0
  rw [gamma_zero,sub_self,zero_add] at h
  rw [← one_div,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ zero_le_one
  rwa [mul_pow,Real.sq_sqrt (by positivity),one_pow,mul_comm]

end Bilayer.Resolution
