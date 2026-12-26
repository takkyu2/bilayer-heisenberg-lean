module

public import Bilayer.Signal.Point
public import Bilayer.Cert.Ledger

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Signal
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Averaging polynomials with an optional inverse square-root term -/

open Cert

def flat (f : List ℤ) (k b : ℤ) : Bool :=
  decide (1000000 * raw 0 f + 1285765 * k * 4^f.length < 1000000 * b * 4^f.length)

def slant (f : List ℤ) (k b : ℤ) : Bool :=
  decide (100000 * (4*raw 0 f + raw 1 f) + 161344 * k * 4^(f.length+1) <
    100000 * b * 4^(f.length+1))

variable {f : List ℤ} {k b : ℤ} {s : ℝ}

theorem flat_lt (h : flat f k b) :
    integral 0 f + k*(1285765/1000000:ℝ) < (b:ℝ) := by
  have he : 1000000 * (raw 0 f:ℝ) + 1285765 * k * 4^f.length <
      1000000 * (b:ℝ) * 4^f.length := by
    rw [flat,decide_eq_true_eq] at h
    exact_mod_cast h
  rw [integral,zero_add]
  field_simp
  linarith

theorem slant_lt (h : slant f k b) :
    integral 0 f + integral 1 f + k*(161344/100000:ℝ) < (b:ℝ) := by
  have he : 100000 * (4*(raw 0 f:ℝ)+raw 1 f) + 161344 * k * 4^(f.length+1) <
      100000 * (b:ℝ) * 4^(f.length+1) := by
    rw [slant,decide_eq_true_eq] at h
    exact_mod_cast h
  rw [integral,integral,zero_add,add_comm 1,pow_succ]
  rw [pow_succ] at he
  field_simp
  linarith

theorem grid_flat (f : List ℤ) (hs : s = 1 ∨ s = -1) (hn : f.length < side n) :
    (∑ i : Rung n, horner (s*gamma i) f) = grid n * integral 0 f := by
  simpa only [pow_zero,one_mul] using horner_sum (n:=n) (j:=0) f hs (by omega)

theorem grid_slant (f : List ℤ) (hs : s = 1 ∨ s = -1) (hn : 1+f.length < side n) :
    (∑ i : Rung n, (1+s*gamma i)*horner (s*gamma i) f) =
      grid n * (integral 0 f+integral 1 f) := by
  have h := horner_sum f hs hn
  simp only [pow_one] at h
  simp only [add_mul,one_mul,sum_add_distrib,grid_flat (n:=n) f hs (by omega),h,mul_add]

theorem change_one {a b : ℝ} (f : ℝ → ℝ) (c : ℝ) (hab : a < b)
    (h : ∀ᶠ n in atTop, (∑ i : Rung n, f (gamma i)) ≤ grid n * a) :
    ∀ᶠ n in atTop, (∑ i : Rung n, if gamma i = 1 then c else f (gamma i)) ≤ grid n * b := by
  filter_upwards [h,Row.grid_tendsto.eventually (eventually_ge_atTop ((c-f 1)/(b-a)))] with n hn he
  have ht : c-f 1 ≤ grid n * (b-a) := (div_le_iff₀ (sub_pos.mpr hab)).mp he
  rw [← add_sum_erase _ _ (mem_univ 0),gamma_zero,ite_eq_left rfl]
  rw [← add_sum_erase _ _ (mem_univ 0),gamma_zero] at hn
  have hx : (∑ i ∈ univ.erase (0 : Rung n), if gamma i = 1 then c else f (gamma i)) =
      ∑ i ∈ univ.erase (0 : Rung n), f (gamma i) :=
    sum_congr rfl fun i hi => ite_eq_right (gamma_lt (mem_erase.mp hi).1).ne
  rw [hx]
  linarith

theorem sum_flat (hk : 0 ≤ (k:ℝ)) (h : flat f k b) (c : ℝ) :
    ∀ᶠ n in atTop, (∑ i : Rung n, if gamma i = 1 then c else
      horner (gamma i) f + k*pole (gamma i)) ≤ grid n * b := by
  apply change_one (fun x => horner x f + k*pole x) c (flat_lt h)
  filter_upwards [large_side f.length,pole_sum] with n hn he
  have hh := grid_flat f (.inl rfl) hn
  simp only [one_mul] at hh
  rw [sum_add_distrib,← mul_sum,hh]
  linarith [mul_le_mul_of_nonneg_left he hk]

theorem sum_slant (hk : 0 ≤ (k:ℝ)) (h : slant f k b) (c : ℝ) :
    ∀ᶠ n in atTop, (∑ i : Rung n, (1+gamma i)*(if gamma i = 1 then c else
      horner (gamma i) f + k*pole (gamma i))) ≤ grid n * b := by
  have ht : ∀ z : ℝ, (1+z)*(if z = 1 then c else horner z f + k*pole z) =
      if z = 1 then 2*c else (1+z)*(horner z f + k*pole z) := by
    intro x
    split <;> first | rfl | subst x; ring
  simp only [ht]
  apply change_one (fun x => (1+x)*(horner x f + k*pole x)) (2*c) (slant_lt h)
  filter_upwards [large_side (1+f.length),pole_linear] with n hn he
  have hh := grid_slant f (.inl rfl) hn
  simp only [one_mul] at hh
  simp only [mul_add,sum_add_distrib,hh]
  simp_rw [mul_left_comm (1+gamma _) (k:ℝ)]
  rw [← mul_sum]
  linarith [mul_le_mul_of_nonneg_left he hk]

end Bilayer.Signal
