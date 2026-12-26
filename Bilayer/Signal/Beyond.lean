module

public import Bilayer.Signal.Long
public import Bilayer.Range.Energy1610
public import Bilayer.Signal.W1500
public import Bilayer.Signal.W1535
public import Bilayer.Signal.W1550
public import Bilayer.Signal.W1564
public import Bilayer.Signal.W1580
public import Bilayer.Signal.W1591
public import Bilayer.Signal.W1607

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

theorem long_1500 {ω : State} (hl : 1500/1000 ≤ g) (hr : g ≤ 1535/1000)
    (hω : Bulk g ω) : 1/1000 ≤ bragg ω := by
  have h : Blend.fitsPair W1500.witness W1535.witness 1500 1535 56429911 20424075 100000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.long_interval W1500.holds W1535.holds Range.proven1610 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem long_1535 {ω : State} (hl : 1535/1000 ≤ g) (hr : g ≤ 1550/1000)
    (hω : Bulk g ω) : 1/1000 ≤ bragg ω := by
  have h : Blend.fitsPair W1535.witness W1550.witness 1535 1550 56429911 20424075 100000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.long_interval W1535.holds W1550.holds Range.proven1610 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem long_1550 {ω : State} (hl : 1550/1000 ≤ g) (hr : g ≤ 1564/1000)
    (hω : Bulk g ω) : 1/1000 ≤ bragg ω := by
  have h : Blend.fitsPair W1550.witness W1564.witness 1550 1564 56429911 20424075 100000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.long_interval W1550.holds W1564.holds Range.proven1610 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem long_1564 {ω : State} (hl : 1564/1000 ≤ g) (hr : g ≤ 1580/1000)
    (hω : Bulk g ω) : 1/2500 ≤ bragg ω := by
  have h : Blend.fitsPair W1564.witness W1580.witness 1564 1580 56429911 20424075 40000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.long_interval W1564.holds W1580.holds Range.proven1610 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem long_1580 {ω : State} (hl : 1580/1000 ≤ g) (hr : g ≤ 1591/1000)
    (hω : Bulk g ω) : 1/2500 ≤ bragg ω := by
  have h : Blend.fitsPair W1580.witness W1591.witness 1580 1591 56429911 20424075 40000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.long_interval W1580.holds W1591.holds Range.proven1610 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem long_1591 {ω : State} (hl : 1591/1000 ≤ g) (hr : g ≤ 1607/1000)
    (hω : Bulk g ω) : 1/20000 ≤ bragg ω := by
  have h : Blend.fitsPair W1591.witness W1607.witness 1591 1607 56429911 20424075 5000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.long_interval W1591.holds W1607.holds Range.proven1610 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

end Bilayer.Signal
