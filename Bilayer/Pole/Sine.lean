module

public import Bilayer.Pole.Transverse

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole
open Bilayer.Order Bilayer.Dynamic

variable {n : ℕ}
set_option maxHeartbeats 400000

def point (x : ℝ) : ℂ := ⟨x,Real.sqrt (1-x^2)⟩

theorem point_norm {x : ℝ} (hx : |x| ≤ 1) : ‖point x‖ = 1 := by
  have hs : x^2 ≤ 1 := by nlinarith [sq_abs x,abs_nonneg x]
  have hh := Complex.sq_norm (point x)
  rw [Complex.normSq_apply] at hh
  change ‖point x‖^2 = x*x + Real.sqrt (1-x^2) * Real.sqrt (1-x^2) at hh
  rw [← sq,← sq,Real.sq_sqrt (by linarith)] at hh
  nlinarith [norm_nonneg (point x)]

theorem reverse_power (z : ℂ) (hz : ‖z‖ = 1) (a b : ℕ) (hab : a ≤ b) :
    z^(b-a) = conj (z^a) * z^b := by
  have h : conj (z^a) * z^a = 1 := by
    rw [mul_comm,Complex.mul_conj,← Complex.sq_norm,norm_pow,hz]; norm_num
  conv_rhs => rw [← Nat.add_sub_of_le hab, pow_add]
  rw [← mul_assoc,h,one_mul]

def separation (a b : ℕ) := a-b + (b-a)

theorem difference (z : ℂ) (hz : ‖z‖ = 1) (a b : ℕ) :
    harmonic z.re (separation a b) = (z^a).re*(z^b).re + (z^a).im*(z^b).im := by
  rw [harmonic_pow _ hz]
  rcases le_total a b with h | h
  · rw [show separation a b = b-a by unfold separation; omega,reverse_power z hz a b h]
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  rw [show separation a b = a-b by unfold separation; omega,reverse_power z hz b a h]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

def parallel (odd : Bool) (a : ℕ) (x : ℝ) :=
  if odd then (point x ^ a).im else (point x ^ a).re

def pairWave (odd : Bool) (a b : ℕ) (x : ℝ) :=
  (harmonic x (separation a b) + (if odd then -1 else 1) * harmonic x (a+b))/2

theorem product_to_sum (odd : Bool) (a b : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    parallel odd a x * parallel odd b x = pairWave odd a b x := by
  have h : (point x).re = x := rfl
  have h₁ := difference (point x) (point_norm hx) a b
  have h₂ := harmonic_pow (point x) (point_norm hx) (a+b)
  rw [h] at h₁
  rw [h,pow_add,Complex.mul_re] at h₂
  unfold pairWave
  rw [h₁,h₂]
  cases odd <;> simp [parallel]
  ring

theorem stratum_bound (s : Bool) (x : Coord n) : |stratum s x| ≤ 1 := by
  cases s <;> simpa [stratum,sublatticeSign] using cosC_bound x

end Bilayer.Pole
