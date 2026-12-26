module

public import Bilayer.Quintic.Form

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Quintic
open Cert


/-! # Elimination at a stationary zero

The two partial derivatives of the homogeneous quintic have a common
zero. The vector of its first four powers annihilates the Bézout matrix.
Only the elementary implication to a vanishing determinant is needed. -/

def det {R : Type} [Add R] [Sub R] [Mul R]
    (a b c d e f g h i j : R) :=
  (a*e-b*b)*(h*j-i*i) - (a*f-b*c)*(f*j-i*g) + (a*g-b*d)*(f*i-h*g) +
  (b*f-c*e)*(c*j-i*d) - (b*g-d*e)*(c*i-h*d) + (c*g-d*f)*(c*g-d*f)

theorem det_zero {a b c d e f g h i j : ℝ} (t : ℝ)
    (ha : a+t*(b+t*(c+t*d)) = 0) (hb : b+t*(e+t*(f+t*g)) = 0)
    (hc : c+t*(f+t*(h+t*i)) = 0) (hd : d+t*(g+t*(i+t*j)) = 0) :
    det a b c d e f g h i j = 0 := by
  unfold det
  linear_combination
    (e*(h*j-i*i)-f*(f*j-i*g)+g*(f*i-h*g))*ha -
    (b*(h*j-i*i)-c*(f*j-i*g)+d*(f*i-h*g))*hb +
    (b*(f*j-i*g)-c*(e*j-g*g)+d*(e*i-f*g))*hc -
    (b*(f*i-h*g)-c*(e*i-g*f)+d*(e*h-f*f))*hd

def eliminate {R : Type} [Add R] [Sub R] [Mul R]
    (x₀ x₁ x₂ x₃ x₄ y₀ y₁ y₂ y₃ y₄ : R) :=
  let a := x₁*y₀-x₀*y₁
  let b := x₂*y₀-x₀*y₂
  let c := x₃*y₀-x₀*y₃
  let d := x₄*y₀-x₀*y₄
  let e := c+(x₂*y₁-x₁*y₂)
  let f := d+(x₃*y₁-x₁*y₃)
  let g := x₄*y₁-x₁*y₄
  let h := g+(x₃*y₂-x₂*y₃)
  let i := x₄*y₂-x₂*y₄
  let j := x₄*y₃-x₃*y₄
  det a b c d e f g h i j

theorem elim_zero {x₀ x₁ x₂ x₃ x₄ y₀ y₁ y₂ y₃ y₄ : ℝ} (t : ℝ)
    (hx : x₀+t*(x₁+t*(x₂+t*(x₃+t*x₄))) = 0)
    (hy : y₀+t*(y₁+t*(y₂+t*(y₃+t*y₄))) = 0) :
    eliminate x₀ x₁ x₂ x₃ x₄ y₀ y₁ y₂ y₃ y₄ = 0 := by
  refine det_zero t ?_ ?_ ?_ ?_
  · linear_combination (x₁+t*(x₂+t*(x₃+t*x₄)))*hy - (y₁+t*(y₂+t*(y₃+t*y₄)))*hx
  · linear_combination (x₂+t*(x₃+t*x₄))*hy - (y₂+t*(y₃+t*y₄))*hx
  · linear_combination (x₃+t*x₄)*hy - (y₃+t*y₄)*hx
  · linear_combination x₄*hy - y₄*hx

def Form.test (f : Form ℝ) :=
  eliminate f.l (2*f.m) (3*f.n) (4*f.p) (5*f.q) (5*f.k) (4*f.l) (3*f.m) (2*f.n) f.p

theorem Form.test_zero {f : Form ℝ} {t : ℝ} (h : f.atR t = 0) (d : f.slope t = 0) :
    f.test = 0 := by
  unfold test
  refine elim_zero t ?_ ?_
  · unfold slope at d
    linear_combination d
  · unfold atR at h
    unfold slope at d
    linear_combination 5*h-t*d

end Bilayer.Quintic
