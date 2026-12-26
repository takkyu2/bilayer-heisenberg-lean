module

public import Bilayer.Signal.Long
public import Bilayer.Range.Energy1610
public import Bilayer.Signal.W1562
public import Bilayer.Signal.W1581
public import Bilayer.Signal.W1603
public import Bilayer.Signal.W1616
public import Bilayer.Signal.W1618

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

theorem extra_1562 {ω : State} (hl : 1562/1000 ≤ g) (hr : g ≤ 1581/1000)
    (hω : Bulk g ω) : 1/1000 ≤ bragg ω := by
  have h : Blend.fitsPair W1562.witness W1581.witness 1562 1581 56429911 20424075 100000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.long_interval W1562.holds W1581.holds Range.proven1610 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem extra_1581 {ω : State} (hl : 1581/1000 ≤ g) (hr : g ≤ 1603/1000)
    (hω : Bulk g ω) : 1/2500 ≤ bragg ω := by
  have h : Blend.fitsPair W1581.witness W1603.witness 1581 1603 56429911 20424075 40000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.long_interval W1581.holds W1603.holds Range.proven1610 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem extra_1603 {ω : State} (hl : 1603/1000 ≤ g) (hr : g ≤ 1616/1000)
    (hω : Bulk g ω) : 1/20000 ≤ bragg ω := by
  have h : Blend.fitsPair W1603.witness W1616.witness 1603 1616 56429911 20424075 5000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.long_interval W1603.holds W1616.holds Range.proven1610 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem extra_1616 {ω : State} (hl : 1616/1000 ≤ g) (hr : g ≤ 1618/1000)
    (hω : Bulk g ω) : 1/20000 ≤ bragg ω := by
  have h : Blend.fitsPair W1616.witness W1618.witness 1616 1618 56429911 20424075 5000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.long_interval W1616.holds W1618.holds Range.proven1610 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

end Bilayer.Signal
