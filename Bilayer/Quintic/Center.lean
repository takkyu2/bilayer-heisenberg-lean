module

public import Bilayer.Quintic.Interval
public import Bilayer.Range.Energy190
public import Bilayer.Range.Energy1610
public import Bilayer.Quintic.W134
public import Bilayer.Quintic.W140
public import Bilayer.Quintic.W158
public import Bilayer.Quintic.W1581
public import Bilayer.Quintic.W1636

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Quintic
open Translation Response Bilayer.Order Bilayer.Dynamic

open Ward hiding wave kernel
open Signal

variable {g : ℝ}

/-! # Fourth moments on a coupling interval -/

set_option maxRecDepth 40000
set_option maxHeartbeats 48000000

theorem band134 {ω : State} (hl : 134/1000 ≤ g) (hr : g ≤ 140/1000)
    (hω : Bulk g ω) : 1/1000 ≤ bragg ω := by
  have h : Quintic.fitsPair W134.witness W140.witness 134 140 66081235 9237784 100000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W134.holds W140.holds Range.proven190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band140 {ω : State} (hl : 140/1000 ≤ g) (hr : g ≤ 158/1000)
    (hω : Bulk g ω) : 1/1000 ≤ bragg ω := by
  have h : Quintic.fitsPair W140.witness W158.witness 140 158 66081235 9237784 100000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W140.holds W158.holds Range.proven190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band1581 {ω : State} (hl : 1581/1000 ≤ g) (hr : g ≤ 1636/1000)
    (hω : Bulk g ω) : 1/1000 ≤ bragg ω := by
  have h : Quintic.fitsPair W1581.witness W1636.witness 1581 1636 56429911 20424075 100000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W1581.holds W1636.holds Range.proven1610 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

end Bilayer.Quintic
