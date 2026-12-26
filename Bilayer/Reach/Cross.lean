module

public import Bilayer.Reach.Evaluate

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

/-! # Displaced starting point for the angular correction -/

open Angular

def off (m : ℕ) (b : Bool) := advance m (initial b (Angular.step b))
def turn (m : ℕ) (b : Bool) := Lin.compact (Lin.diff (wide (m+2) b) (Lin.mul 16 (off m b)))

variable (hn : 26 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
include hn hg hu

theorem off_val (hm : m ≤ 11) (b : Bool) :
    Lin.val u (off m b) = 96 * 𝔼 p, cross p.1 * symbol m b p * spectrum u p 3 := by
  have h : NearAll 1 (initial b (Angular.step b)) := by simp [NearAll,initial,Close,Pauli.Patch.Inside,Angular.step]
  rw [off,advance_val hn hg hu (by omega : 1 + m ≤ 12) h,diagonal_measured]
  cases b <;> simp [initial,tally]

theorem turn_val (hm : m ≤ 10) (b : Bool) :
    Lin.val u (turn m b) =
      96 * 𝔼 p, 16*Angular.weight p.1 * symbol m b p * spectrum u p 3 := by
  rw [turn,Lin.val_compact,Lin.val_diff,wide_val hn hg hu (by omega),Lin.val_mul,
    off_val hn hg hu (by omega)]
  push_cast
  simp only [mul_expect,← expect_sub_distrib]
  refine expect_congr rfl fun p _ => ?_
  have he : (4*zeta p)^2 = 16*(gamma p.1)^2 := by
    rcases p with ⟨p,_|_⟩ <;> simp [zeta,parityM,sublatticeSign] <;> ring
  simp only [symbol,pow_add,he]
  unfold Angular.weight gamma cross
  ring

end Bilayer.Reach
