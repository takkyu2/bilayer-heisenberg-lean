module

public import Bilayer.Signal.Margin

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Quintic
open Cert

open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open Signal
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Coefficients through rung degree four before blending -/

def factor (l r : ℤ) (k j : ℕ) : ℤ :=
  match k,j with
  | 0,0 => 1000000000000
  | 0,1 => 4000000000000
  | 0,2 => 6000000000000
  | 0,3 => 4000000000000
  | 0,4 => 1000000000000
  | 1,0 => 1000000000*l
  | 1,1 => 1000000000*(3*l+r)
  | 1,2 => 1000000000*(3*l+3*r)
  | 1,3 => 1000000000*(l+3*r)
  | 1,4 => 1000000000*r
  | 2,0 => 1000000*l^2
  | 2,1 => 1000000*(2*l^2+2*l*r)
  | 2,2 => 1000000*(l^2+4*l*r+r^2)
  | 2,3 => 1000000*(2*l*r+2*r^2)
  | 2,4 => 1000000*r^2
  | 3,0 => 1000*l^3
  | 3,1 => 1000*(l^3+3*l^2*r)
  | 3,2 => 1000*(3*l^2*r+3*l*r^2)
  | 3,3 => 1000*(3*l*r^2+r^3)
  | 3,4 => 1000*r^3
  | 4,0 => l^4
  | 4,1 => 4*l^3*r
  | 4,2 => 6*l^2*r^2
  | 4,3 => 4*l*r^3
  | 4,4 => r^4
  | _,_ => 0

def part (l r : ℤ) (j : ℕ) (L : Lin) : Lin :=
  L.map fun t => (t.1,0,t.2.2 * factor l r t.2.1 j)

def short (L : Lin) := L.all fun t => decide (t.2.1 ≤ 4)

variable {x y : ℝ} {l r : ℤ} {u : Wave (box n g)}

theorem identity (h : y+x = 1) (he : 1000*g = l*y+r*x) {k : ℕ} (hk : k ≤ 4) :
    1000000000000*g^k =
      y^4*factor l r k 0 + y^3*x*factor l r k 1 +
      y^2*x^2*factor l r k 2 + y*x^3*factor l r k 3 + x^4*factor l r k 4 := by
  calc
    _ = 1000000000000*(y+x)^(4-k)*(((l:ℝ)*y+r*x)/1000)^k := by
      rw [← he,h,one_pow,show 1000*g/1000 = g by ring,mul_one]
    _ = _ := by
      interval_cases k <;> norm_num [factor] <;> ring

theorem expand (h : y+x = 1) (he : 1000*g = l*y+r*x) {L : Lin} (hL : short L) :
    1000000000000*Lin.val u L =
      y^4*Lin.val u (part l r 0 L) + y^3*x*Lin.val u (part l r 1 L) +
      y^2*x^2*Lin.val u (part l r 2 L) + y*x^3*Lin.val u (part l r 3 L) + x^4*Lin.val u (part l r 4 L) := by
  induction L with
  | nil => simp [part]
  | cons t L ih =>
    rw [short,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hL
    simp only [part,List.map_cons,Lin.val_cons,pow_zero,mul_one,Int.cast_mul]
    specialize ih hL.2
    unfold part at ih
    linear_combination ih + (obs u t.1 * t.2.2) * identity h he hL.1

end Bilayer.Quintic
