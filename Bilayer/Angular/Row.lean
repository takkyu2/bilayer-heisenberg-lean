module

public import Bilayer.Angular.Measured
public import Bilayer.Station.Criterion

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Angular
open Translation Response Bilayer.Order Bilayer.Dynamic

open Ward hiding wave kernel amplitude
open scoped BigOperators
open Cert Signal
variable {n m : ℕ} {g : ℝ} {u : Wave (box n g)}

/-! # Local expansion of the angular multiplier -/

def shifted (k m : ℕ) (b : Bool) :=
  let x := Lin.radialLin k m (step b)
  if b then Lin.mul (-1) x else x

def row (k m : ℕ) (b : Bool) :=
  Lin.compact (Lin.diff (Station.read k (m+2) b) (Lin.mul 16 (shifted k m b)))

variable {k : ℕ} (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hk : k=0 ∨ k=2 ∨ k=3) (hm : m ≤ 2)

include hn hg hu hk hm

theorem shifted_val (b : Bool) :
    Lin.val u (shifted k m b) = 96 * 𝔼 p, cross p.1 * symbol m b p * spectrum u p k := by
  have hc : Close (4-m) (step b) := by simp [Close,Pauli.Patch.Inside,step]; omega
  have h := Lin.radialLin_val hn hg hu hk (show m ≤ 4 by omega) hc
  rw [diagonal_measured,shifted]
  split
  · rw [Lin.val_mul,h]; push_cast; ring
  exact h

theorem row_val (b : Bool) :
    Lin.val u (row k m b) =
      96 * 𝔼 p, 16*weight p.1 * symbol m b p * spectrum u p k := by
  rw [row,Lin.val_compact,Lin.val_diff,Station.read_eq,Signal.lookup_eq,
    Lin.row_val hn hg hu hk (show m+2 ≤ 4 by omega), Lin.val_mul,shifted_val hn hg hu hk hm]
  push_cast
  simp only [mul_expect,← expect_sub_distrib]
  refine expect_congr rfl fun p _ => ?_
  have he : (4*zeta p)^2 = 16*(gamma p.1)^2 := by
    rcases p with ⟨p,_|_⟩ <;> simp [zeta,parityM,sublatticeSign] <;> ring
  simp only [symbol,pow_add,he]
  unfold weight gamma cross
  ring

end Bilayer.Angular
