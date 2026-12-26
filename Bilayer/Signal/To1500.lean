module

public import Bilayer.Signal.Interval
public import Bilayer.Sweep.Values
public import Bilayer.Sweep.Refined
public import Bilayer.Signal.W1370
public import Bilayer.Signal.W1500

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Signal
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Whole intervals in the physical coupling -/

set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

theorem interval1370 {ω : State} (hl : 1370/1000 ≤ g) (hr : g ≤ 1500/1000)
    (hω : Bulk g ω) : 1/1000 ≤ bragg ω := by
  have h : Blend.fitsPair W1370.witness W1500.witness 1370 1500 58293645 18779054 100000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.interval W1370.holds W1500.holds Sweep.verified1410 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

end Bilayer.Signal
