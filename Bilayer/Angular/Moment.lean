module

public import Bilayer.Angular.Diagonal

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Angular
open Translation Bilayer.Order

variable {n m : ℕ} {g : ℝ}

/-! # The squared difference of the two cosine coordinates -/

open Cert

def weight (k : Rung n) := ((cosC k.1 - cosC k.2)/2)^2

theorem weight_bounds (k : Rung n) : 0 ≤ weight k ∧ weight k ≤ 1-(gamma k)^2 := by
  constructor
  · exact sq_nonneg _
  have h (i : Coord n) : cosC i ^ 2 ≤ 1 := by
    have hx : |cosC i| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (unitC_norm _)
    nlinarith [(abs_le.mp hx).1,(abs_le.mp hx).2]
  unfold weight gamma
  nlinarith [h k.1,h k.2]

theorem weight_zero (k : Rung n) (h : gamma k = 1) : weight k = 0 := by
  have hh := weight_bounds k
  rw [h] at hh
  linarith

def count (m : ℕ) : ℤ := walks (m+2) - 16*(diagonal m:ℤ)

theorem weighted (hm : m+2 < side n) :
    ∑ k : Rung n, weight k * gamma k ^ m = grid n * (count m:ℝ) / 4^(m+2) := by
  have he (k : Rung n) : weight k * gamma k ^ m =
      gamma k ^ (m+2) - gamma k ^ m * (cosC k.1 * cosC k.2) := by
    rw [weight,gamma,pow_add]; ring
  simp only [he,sum_sub_distrib,sum_walk hm,sum_cos_cos hm,count,walks_eq,walkMoment]
  push_cast
  rw [pow_add]
  field_simp
  ring

theorem signed {s : ℝ} (hs : s = 1 ∨ s = -1) (hm : m+2 < side n) :
    ∑ k : Rung n, weight k * (s*gamma k) ^ m = grid n * (count m:ℝ) / 4^(m+2) := by
  simp only [mul_pow,mul_left_comm (weight _) (s^m),← mul_sum,weighted hm]
  rcases hs with rfl | rfl
  · simp
  by_cases he : m%2 = 0
  · rw [show (-1:ℝ)^m = 1 from Even.neg_one_pow (Nat.even_iff.mpr he),one_mul]
  simp [count,walks,diagonal,he]

def rawY : ℕ → List ℤ → ℤ
  | _, [] => 0
  | j, a::p => a * count j * 4^(p.length+1) + rawY (j+1) p

def meanY (j : ℕ) (p : List ℤ) := (rawY j p:ℝ) / 4^(j+2+p.length)

theorem mean_cons (a : ℤ) (p : List ℤ) (m : ℕ) :
    meanY m (a::p) = a * ((count m:ℝ) / 4^(m+2)) + meanY (m+1) p := by
  rw [meanY,meanY,rawY,List.length_cons,
    show m+1+2+p.length = m+2+(p.length+1) by omega,pow_add (4:ℝ) (m+2) (p.length+1)]
  push_cast
  field_simp

theorem mean_sum (f : List ℤ) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hm : m+2+f.length < side n) :
    (∑ k : Rung n, weight k * (s*gamma k)^m * horner (s*gamma k) f) =
      grid n * meanY m f := by
  induction f generalizing m with
  | nil => simp [horner,meanY,rawY]
  | cons a f ih =>
    have h (k : Rung n) : weight k * (s*gamma k)^m * horner (s*gamma k) (a::f) =
        weight k * (s*gamma k)^m * a +
        weight k * (s*gamma k)^(m+1) * horner (s*gamma k) f := by rw [horner,pow_succ]; ring
    rw [sum_congr rfl fun k _ => h k,sum_add_distrib,← sum_mul,signed hs (by omega),
      ih (by simp only [List.length_cons] at hm; omega),mean_cons]
    ring

end Bilayer.Angular
