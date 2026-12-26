module

public import Bilayer.Dynamic.Probe

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Signal
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Nonnegativity on a half ray via the larger critical point of a cubic -/

variable {a b c t v w : ℝ}

def cubic (w a v b : ℝ) : Prop :=
  let i := v^2-3*b*a
  let j := -2*v^3+9*b*v*a-27*b^2*w
  w ≤ 0 ∧ (0 ≤ 4*b*a-v^2 ∨ 0 ≤ v ∧ 0 ≤ j ∧ 0 ≤ j^2-4*i^3)

theorem cube_le {i j : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (h : 0 ≤ j^2-4*i^3) :
    2 * i * √i ≤ j := by
  have he : (2*i*√i)^2 = 4*i^3 := by rw [mul_pow,Real.sq_sqrt hi]; ring
  nlinarith [show 0 ≤ 2*i*√i by positivity]

theorem cubic_ok (h : cubic w a v b) (hb : 0 < b) (ht : 0 ≤ t) :
    0 ≤ -w + t*(a+t*(-v+t*b)) := by
  rcases h with ⟨hw, h|⟨hv,hj,hj'⟩⟩
  · refine add_nonneg (neg_nonneg.mpr hw) (mul_nonneg ht ?_)
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4*b by positivity)
    nlinarith [sq_nonneg (2*b*t-v)]
  let i := v^2-3*b*a
  let j := -2*v^3+9*b*v*a-27*b^2*w
  by_cases ha : 0 ≤ 4*b*a-v^2
  · refine add_nonneg (neg_nonneg.mpr hw) (mul_nonneg ht ?_)
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4*b by positivity)
    nlinarith [sq_nonneg (2*b*t-v)]
  have hi : 0 ≤ i := by unfold i; nlinarith [sq_nonneg v]
  have hs : (√i)^2 = v^2-3*b*a := Real.sq_sqrt hi
  have hp : 0 ≤ -v+2*√i := by nlinarith [Real.sqrt_nonneg i]
  have h₀ : 0 ≤ j-2*i*√i := sub_nonneg.mpr (cube_le hi hj hj')
  have h₁ := mul_nonneg (sq_nonneg (3*b*t-v-√i)) (add_nonneg (show 0 ≤ 3*b*t by positivity) hp)
  apply nonneg_of_mul_nonneg_right _ (show 0 < 27*b^2 by positivity)
  unfold i j at h₀
  linear_combination h₀ + h₁ + (-9*b*t+3*v+2*√i)*hs

end Bilayer.Signal
