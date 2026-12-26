module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Bitwise

@[expose] public section
noncomputable section

namespace Bilayer.Cert
open Finset


/-! # Signed finite expansions checked with one bit mask

The base is 2^(w+1); the sum of absolute coefficients is < 2^w.
Checking the high bit of each digit then detects every negative
coefficient. Only kernel arithmetic is used. -/

def base (w : ℕ) := 2 ^ (w+1)
def mask (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (mask w n <<< (w+1)) ||| (2^w)

def safe (w n : ℕ) (a : ℤ) : Bool := decide (0 ≤ a) && ((a.toNat &&& mask w n) == 0)

theorem low {w n a : ℕ} (h : a &&& mask w (n+1) = 0) :
    a % base w < 2^w := by
  have e := congrArg (fun x : ℕ => x.testBit w) h
  simp only [mask,Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,decide_true,
    Bool.or_true,Bool.and_true,Nat.zero_testBit] at e
  have he : (a % base w).testBit w = false := by
    rw [base,Nat.testBit_mod_two_pow,e,Bool.and_false]
  by_contra! hl
  have hu := Nat.mod_lt a (show 0 < base w by unfold base; positivity)
  have hh : (a % base w) / 2^w = 1 := by
    apply Nat.div_eq_of_lt_le
    · simpa
    · simpa only [base,pow_succ,mul_comm] using hu
  rw [Nat.testBit_eq_decide_div_mod_eq,hh] at he
  contradiction

theorem high {w n a : ℕ} (h : a &&& mask w (n+1) = 0) :
    a / base w &&& mask w n = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e := congrArg (fun x : ℕ => x.testBit (i+(w+1))) h
  simp only [mask,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.add_sub_cancel,Nat.zero_testBit,Nat.le_add_left,decide_true,Bool.true_and] at e
  rw [base,Nat.testBit_and,Nat.testBit_div_two_pow,Nat.zero_testBit]
  cases ha : a.testBit (i+(w+1)) <;> cases hb : (mask w n).testBit i <;>
    simp_all

theorem safe_step {w n : ℕ} {a c t : ℤ} (hs : safe w (n+1) a)
    (hc : |c| < ((2^w:ℕ):ℤ)) (he : a = c + (base w:ℤ) * t) :
    0 ≤ c ∧ safe w n t := by
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at *
  obtain ⟨ha,hm⟩ := hs
  have h₁ := low hm
  have h₂ := high hm
  have h₃ : a = (a.toNat % base w : ℕ) + (base w:ℤ) * (a.toNat / base w : ℕ) := by
    exact (Int.toNat_of_nonneg ha).symm.trans (by exact_mod_cast (Nat.mod_add_div a.toNat (base w)).symm)
  have heq : t = (a.toNat / base w : ℕ) := by
    have hb : (base w:ℤ) = 2 * ((2^w:ℕ):ℤ) := by simp [base,pow_succ,mul_comm]
    by_contra hne
    have h₄ : (base w:ℤ) ≤ |(base w:ℤ) * (t - (a.toNat / base w : ℕ))| := by
      rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
      exact le_mul_of_one_le_right (by positivity)
        (by have hh := abs_pos.mpr (sub_ne_zero.mpr hne); omega)
    rw [mul_sub] at h₄
    rw [abs_lt] at hc
    exact (not_lt.mpr h₄) (abs_lt.mpr ⟨by omega,by omega⟩)
  rw [heq,Int.toNat_natCast]
  have : c = (a.toNat % base w : ℕ) := by rw [heq] at he; linarith
  exact ⟨by omega,by positivity,h₂⟩


variable {I : Type} [Fintype I]

def evalInt (a : I → ℤ) (d : I → ℕ) (x : ℤ) := ∑ i, a i * x ^ d i
def evalReal (a : I → ℤ) (d : I → ℕ) (x : ℝ) := ∑ i, (a i : ℝ) * x ^ d i

def zeroth (a : I → ℤ) (d : I → ℕ) : ℤ := ∑ i, if d i = 0 then a i else 0
def rest (a : I → ℤ) (d : I → ℕ) (i : I) := if d i = 0 then 0 else a i

theorem splitInt (a : I → ℤ) (d : I → ℕ) (x : ℤ) :
    evalInt a d x = zeroth a d + x * evalInt (rest a d) (fun i => d i - 1) x := by
  unfold evalInt zeroth
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases hi : d i <;> simp [rest,hi,pow_succ]
  ring

theorem splitReal (a : I → ℤ) (d : I → ℕ) (x : ℝ) :
    evalReal a d x = (zeroth a d : ℝ) + x * evalReal (rest a d) (fun i => d i - 1) x := by
  unfold evalReal zeroth
  rw [Int.cast_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases hi : d i <;> simp [rest,hi,pow_succ]
  ring

theorem eval_nonneg {w n : ℕ} {a : I → ℤ} {d : I → ℕ}
    (ha : ∑ i, |a i| < ((2^w:ℕ):ℤ)) (hd : ∀ i, d i ≤ n)
    (hs : safe w n (evalInt a d (base w))) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ evalReal a d x := by
  induction n generalizing a d with
  | zero =>
    have he (i : I) : d i = 0 := Nat.eq_zero_of_le_zero (hd i)
    have hh := of_decide_eq_true (Bool.and_eq_true_iff.mp hs).1
    simp only [evalInt,he,pow_zero,mul_one] at hh
    simp only [evalReal,he,pow_zero,mul_one,← Int.cast_sum]
    exact_mod_cast hh
  | succ n ih =>
    have hz : |zeroth a d| < ((2^w:ℕ):ℤ) := by
      refine lt_of_le_of_lt ?_ ha
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by split <;> simp)
    obtain ⟨h₀,h₁⟩ := safe_step hs hz (splitInt a d _)
    rw [splitReal]
    refine add_nonneg (by exact_mod_cast h₀) (mul_nonneg hx (ih ?_ ?_ h₁))
    · refine lt_of_le_of_lt ?_ ha
      exact sum_le_sum fun i _ => by unfold rest; split <;> simp
    intro i
    have := hd i
    omega

end Bilayer.Cert
