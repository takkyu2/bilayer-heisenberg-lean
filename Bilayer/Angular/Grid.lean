module

public import Bilayer.Angular.Endpoint

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Angular
open Translation Response Bilayer.Order Bilayer.Dynamic

open Ward hiding wave kernel amplitude
open scoped BigOperators
open Cert Signal
variable {n m : ℕ} {g : ℝ}

/-! # Integral charges for the two polynomial increments -/

def flat (f : List ℤ) (b : ℤ) : Bool :=
  decide (rawY 0 f ≤ b * 4^(2+f.length))

def slant (f : List ℤ) (b : ℤ) : Bool :=
  decide (4*rawY 0 f + rawY 1 f ≤ b * 4^(3+f.length))

def check (v : Totals) (d : Shift) : Prop :=
  flat d.a v.u ∧ slant d.a v.t ∧ slant d.altA v.t' ∧ flat d.d v.d ∧ flat d.altD v.d'

instance (v : Totals) (d : Shift) : Decidable (check v d) := by unfold check; infer_instance

variable {f : List ℤ} {s : ℝ} {b : ℤ}

theorem flat_le (h : flat f b) : meanY 0 f ≤ b := by
  rw [meanY,div_le_iff₀ (by positivity)]
  rw [flat,decide_eq_true_eq] at h
  exact_mod_cast h

theorem slant_le (h : slant f b) : meanY 0 f + meanY 1 f ≤ b := by
  have he : 4 * (rawY 0 f:ℝ) + rawY 1 f ≤ b * 4^(3+f.length) := by
    rw [slant,decide_eq_true_eq] at h
    exact_mod_cast h
  rw [meanY,meanY,show 1+2+f.length = 0+2+f.length+1 by omega,pow_succ]
  rw [show 3+f.length = 0+2+f.length+1 by omega,pow_succ] at he
  field_simp
  linarith

theorem pure_mean (f : List ℤ) (hs : s = 1 ∨ s = -1) (h : 2+f.length < side n) :
    (∑ k : Rung n, weight k * horner (s*gamma k) f) = grid n * meanY 0 f := by
  simpa only [pow_zero,mul_one] using mean_sum (m:=0) f hs h

theorem grid_flat (h : flat f b) (hs : s = 1 ∨ s = -1) :
    ∀ᶠ n in atTop, (∑ k : Rung n, weight k * horner (s*gamma k) f) ≤ grid n * b := by
  filter_upwards [large_side (2+f.length)] with n hn
  exact (pure_mean f hs hn).trans_le (mul_le_mul_of_nonneg_left (flat_le h) (grid_pos _).le)

theorem grid_slant (h : slant f b) (hs : s = 1 ∨ s = -1) :
    ∀ᶠ n in atTop, (∑ k : Rung n, weight k * ((1+s*gamma k)*horner (s*gamma k) f)) ≤ grid n * b := by
  filter_upwards [large_side (3+f.length)] with n hn
  have hh := mean_sum (m:=1) f hs hn
  simp only [pow_one,← mul_assoc] at hh
  simp only [add_mul,one_mul,mul_add,← mul_assoc,sum_add_distrib]
  rw [pure_mean f hs (by omega),hh,← mul_add]
  exact mul_le_mul_of_nonneg_left (slant_le h) (grid_pos _).le

def combine (s v : Totals) : Totals :=
  ⟨s.u+v.u,s.t+v.t,s.t'+v.t',s.d+v.d,s.d'+v.d'⟩

end Bilayer.Angular
