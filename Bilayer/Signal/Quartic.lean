module

public import Bilayer.Signal.Cubic

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Signal
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # A sufficient condition for global nonnegativity of a quartic -/

variable {a b c t v w x i j q r : ℝ}

def quartic (c w a v b : ℝ) : Prop :=
  let q := 4*b*c
  let h := 2*q+v*w
  let i := a^2+3*(q-v*w)
  let j := -2*a^3+9*a*(v*w-q)+27*(a*q-b*w^2-c*v^2)
  0 ≤ a ∧ 0 ≤ i ∧ (0 ≤ j ∨ 0 ≤ 4*i^3-j^2) ∧
    (0 ≤ 8*b*a-3*v^2 ∨ 0 ≤ 16*b^2*i-(8*b*a-3*v^2)^2) ∧
    (0 ≤ 4*a^2*q-h^2 ∨ (0 ≤ h ∧ 0 ≤ 9*q-a^2))

theorem det_ok (hi : 0 ≤ i) (hj : 0 ≤ j ∨ 0 ≤ 4*i^3-j^2) :
    0 ≤ j+2*i*√i := by
  rcases hj with hj|hj
  · positivity
  have he : (2*i*√i)^2 = 4*i^3 := by rw [mul_pow,Real.sq_sqrt hi]; ring
  have e : -j ≤ 2*i*√i := le_of_sq_le_sq (by rw [neg_sq,he]; linarith) (by positivity)
  linarith

theorem disk (ha : 0 ≤ a) (hi : 0 ≤ i) (he : i = a^2+3*(q-v*w))
    (hq : 0 ≤ q) (h : 0 ≤ 4*a^2*q-(2*q+v*w)^2 ∨ (0 ≤ 2*q+v*w ∧ 0 ≤ 9*q-a^2)) :
    ((a-√i)/3)^2 ≤ q := by
  have hq' := Real.sq_sqrt hq
  have hi' := Real.sq_sqrt hi
  have he' : (2*a*√q)^2 = 4*a^2*q := by rw [mul_pow,hq']; ring
  have ha' : 0 ≤ 2*a*√q := by positivity
  have hb : √i ≤ a+3*√q := by
    have hl : -(2*q+v*w) ≤ 2*a*√q := by
      rcases h with h|h
      · exact le_of_sq_le_sq (by rw [neg_sq,he']; linarith) ha'
      · exact (neg_nonpos.mpr h.1).trans ha'
    exact le_of_sq_le_sq (by rw [hi',he]; nlinarith) (by positivity)
  have hc : a-3*√q ≤ √i := by
    rcases h with h|h
    · have hu : 2*q+v*w ≤ 2*a*√q := le_of_sq_le_sq (by rw [he']; linarith) ha'
      exact le_of_sq_le_sq (by rw [hi',he]; nlinarith) (by positivity)
    · have hu : a ≤ 3*√q := le_of_sq_le_sq (by rw [mul_pow,hq']; linarith [h.2]) (by positivity)
      exact (sub_nonpos.mpr hu).trans (Real.sqrt_nonneg _)
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)]

theorem sign_sq {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hx : x^2 ≤ r*s) (t : ℝ) :
    0 ≤ r*t^2-2*x*t+s := by
  have h : 2*x*t ≤ r*t^2+s := le_of_sq_le_sq (by
    nlinarith [sq_nonneg (r*t^2-s),mul_le_mul_of_nonneg_right hx (sq_nonneg t)]) (by positivity)
  linarith

end Bilayer.Signal
