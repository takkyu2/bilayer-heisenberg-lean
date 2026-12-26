module

public import Bilayer.Signal.Quartic

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Signal
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Determinant and square completion for the frequency bound -/

variable {a b c t v w x i : ℝ}

def det (c w a v b x : ℝ) :=
  x^3-a*x^2+(v*w-4*b*c)*x+a*(4*b*c)-b*w^2-c*v^2

theorem det_eval (hc : i = a^2+3*(4*b*c-v*w)) (hi : 0 ≤ i) :
    27 * det c w a v b ((a-√i)/3) =
      -2*a^3+9*a*(v*w-4*b*c)+27*(a*(4*b*c)-b*w^2-c*v^2) + 2*i*√i := by
  unfold det
  linear_combination (-√i)*(Real.sq_sqrt hi) - 3*√i*hc

theorem alpha (hb : 0 < b) (hi : 0 ≤ i)
    (h : 0 ≤ 8*b*a-3*v^2 ∨ 0 ≤ 16*b^2*i-(8*b*a-3*v^2)^2) :
    0 ≤ 4*b*(a-(a-√i)/3)-v^2 := by
  have ht : 0 ≤ 4*b*√i := by positivity
  rcases h with h|h
  · linarith
  have he : (4*b*√i)^2 = 16*b^2*i := by rw [mul_pow,Real.sq_sqrt hi]; ring
  have h' := le_of_sq_le_sq (a:=-(8*b*a-3*v^2)) (by rw [neg_sq,he]; linarith) ht
  linarith

theorem quartic_ok (h : quartic c w a v b) (hb : 0 < b) (hc : 0 ≤ c) (t : ℝ) :
    0 ≤ c+t*(-w+t*(a+t*(-v+t*b))) := by
  rcases h with ⟨ha,hi,hj,hr,hs⟩
  let i := a^2+3*(4*b*c-v*w)
  let x := (a-√i)/3
  have h₁ : 0 ≤ 4*b*(a-x)-v^2 := alpha hb hi hr
  have h₂ : 0 ≤ 4*b*c-x^2 :=
    sub_nonneg.mpr (disk ha hi rfl (by positivity) hs)
  have h₃ : 0 ≤ det c w a v b x := by
    apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 27 by norm_num)
    rw [show x = (a-√i)/3 from rfl,det_eval rfl hi]
    exact det_ok hi hj
  have h₄ : (2*b*w-v*x)^2 ≤ (4*b*(a-x)-v^2)*(4*b*c-x^2) := by
    unfold det at h₃
    linear_combination 4*b*h₃
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*b by positivity)
  linear_combination sign_sq h₁ h₂ h₄ t + sq_nonneg (2*b*t^2-v*t+x)

def safe (c w a v b : ℝ) : Prop := cubic w a v b ∨ quartic c w a v b

theorem safe_ok (h : safe c w a v b) (hb : 0 < b) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    0 ≤ c+t*(-w+t*(a+t*(-v+t*b))) := by
  rcases h with h|h
  · exact add_nonneg hc (mul_nonneg ht (cubic_ok h hb ht))
  · exact quartic_ok h hb hc t

end Bilayer.Signal
