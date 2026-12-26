module

public import Bilayer.Quintic.Interval
public import Bilayer.Range.Energy1610
public import Bilayer.Quintic.W1636
public import Bilayer.Quintic.W1656
public import Bilayer.Quintic.W1667

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Quintic
open Translation Response Bilayer.Order Bilayer.Dynamic

open Ward hiding wave kernel
open Signal

variable {g : ℝ}

/-! # Intervals towards rung order -/

set_option maxRecDepth 40000
set_option maxHeartbeats 48000000

theorem band1636 {ω : State} (hl : 1636/1000 ≤ g) (hr : g ≤ 1656/1000)
    (hω : Bulk g ω) : 1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair W1636.witness W1656.witness 1636 1656 56429911 20424075 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W1636.holds W1656.holds Range.proven1610 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band1656 {ω : State} (hl : 1656/1000 ≤ g) (hr : g ≤ 1667/1000)
    (hω : Bulk g ω) : 1/20000 ≤ bragg ω := by
  have h : Quintic.fitsPair W1656.witness W1667.witness 1656 1667 56429911 20424075 5000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W1656.holds W1667.holds Range.proven1610 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

end Bilayer.Quintic
