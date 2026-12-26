module

public import Bilayer.Signal.Split

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Signal
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # A half-ray test that allows either sign of the cubic coefficient -/

namespace Relaxed
variable {a b c t v w : ℝ}

def cubic (w a v b : ℝ) : Prop :=
  let i := v^2-3*b*a
  let j := -2*v^3+9*b*v*a-27*b^2*w
  w ≤ 0 ∧ (0 ≤ 4*b*a-v^2 ∨ (v ≤ 0 ∧ 0 ≤ a) ∨ 0 ≤ j ∧ 0 ≤ j^2-4*i^3)

theorem cubic_ok (h : cubic w a v b) (hb : 0 < b) (ht : 0 ≤ t) :
    0 ≤ -w + t*(a+t*(-v+t*b)) := by
  rcases h with ⟨hw, h|⟨hv,ha⟩|⟨hj,hj'⟩⟩
  · refine add_nonneg (neg_nonneg.mpr hw) (mul_nonneg ht ?_)
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4*b by positivity)
    nlinarith [sq_nonneg (2*b*t-v)]
  · exact add_nonneg (neg_nonneg.mpr hw)
      (mul_nonneg ht (add_nonneg ha (mul_nonneg ht (add_nonneg (neg_nonneg.mpr hv)
        (mul_nonneg ht hb.le)))))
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

def safe (c w a v b : ℝ) : Prop := cubic w a v b ∨ quartic c w a v b

theorem safe_ok (h : safe c w a v b) (hb : 0 < b) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    0 ≤ c+t*(-w+t*(a+t*(-v+t*b))) := by
  rcases h with h|h
  · exact add_nonneg hc (mul_nonneg ht (cubic_ok h hb ht))
  · exact quartic_ok h hb hc t


open Cert Cert.Expr Cert.Formula

def rule₃ (w a v b : Expr) : Formula :=
  let i := v.sq-lit 3*b*a
  let j := lit (-2)*cube v+lit 9*b*v*a-lit 27*b.sq*w
  .both (.nn (-w)) (.either (.nn (lit 4*b*a-v.sq))
    (.either (.both (.nn (-v)) (.nn a)) (.both (.nn j) (.nn (j.sq-lit 4*cube i)))))

def rule (c w a v b : Expr) := either (rule₃ w a v b) (rule₄ c w a v b)

theorem rule_ok (r : ℝ) (c w a v b : Expr) :
    valid r (rule c w a v b) ↔ safe (eval r c) (eval r w) (eval r a) (eval r v) (eval r b) := by
  simp only [rule,rule₃,rule₄,valid,eval_sub,eval_cube,eval,
    safe,cubic,quartic,neg_nonneg]
  norm_num

end Relaxed
end Bilayer.Signal
