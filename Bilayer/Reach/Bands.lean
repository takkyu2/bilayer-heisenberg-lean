module

public import Bilayer.Reach.Plain
public import Bilayer.Reach.Tilt

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Reach
open Translation Response Bilayer.Order Bilayer.Dynamic

open Ward hiding wave kernel amplitude
open scoped BigOperators
open Cert Signal
variable {n m : ℕ} {g : ℝ} {u : Wave (box n g)}

/-! # Extended prices for the third energy moment -/

def combineRows (r : ℕ → Bool → Lin) : ℕ → Band → Lin
  | _, [] => []
  | j, h::v => Lin.mul h.1 (r j false) ++ Lin.mul h.2 (r j true) ++ combineRows r (j+1) v

variable (hn : 26 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)

include hn hg hu in
theorem plain_val (m : ℕ) (B : Band) (hm : m+B.length ≤ 13) :
    Lin.val u (combineRows Plain.cached m B) = 𝔼 p,
      (4*zeta p)^m * amplitude (zeta p) (parityM p) B * spectrum u p 3 := by
  induction B generalizing m with
  | nil => simp [combineRows,amplitude]
  | cons h B ih =>
    rw [List.length_cons] at hm
    have h' : m ≤ 12 := by omega
    simp only [combineRows,Lin.val_append,Lin.val_mul,Plain.cached_eq,wide_val hn hg hu h',
      ih (m+1) (by omega),mul_expect,← expect_add_distrib]
    refine expect_congr rfl fun p _ => ?_
    simp only [symbol,ite_true,Bool.false_eq_true,ite_false,amplitude,pow_succ]
    ring

include hn hg hu in
theorem tilt_val (m : ℕ) (B : Band) (hm : m+B.length ≤ 11) :
    Lin.val u (combineRows Tilt.cached m B) = 𝔼 p,
      (4*zeta p)^m * amplitude (zeta p) (parityM p) B * (16*Angular.weight p.1) * spectrum u p 3 := by
  induction B generalizing m with
  | nil => simp [combineRows,amplitude]
  | cons h B ih =>
    rw [List.length_cons] at hm
    have h' : m ≤ 10 := by omega
    simp only [combineRows,Lin.val_append,Lin.val_mul,Tilt.cached_eq,turn_val hn hg hu h',
      ih (m+1) (by omega),mul_expect,← expect_add_distrib]
    refine expect_congr rfl fun p _ => ?_
    simp only [symbol,ite_true,Bool.false_eq_true,ite_false,amplitude,pow_succ]
    ring

end Bilayer.Reach
