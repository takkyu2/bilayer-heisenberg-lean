module

public import Bilayer.Quintic.Interval
public import Bilayer.Range.Energy1610
public import Bilayer.Wide.W1636
public import Bilayer.Wide.W1644
public import Bilayer.Wide.W1664
public import Bilayer.Wide.W1675

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Wide
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

set_option maxRecDepth 60000
set_option maxHeartbeats 83000000

theorem band1636 (hl : 1636/1000 ≤ g) (hr : g ≤ 1644/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.fitsPair W1636.witness W1644.witness 1636 1644 56429911 20424075 100000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W1636.holds W1644.holds Range.proven1610 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band1644 (hl : 1644/1000 ≤ g) (hr : g ≤ 1664/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair W1644.witness W1664.witness 1644 1664 56429911 20424075 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W1644.holds W1664.holds Range.proven1610 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band1664 (hl : 1664/1000 ≤ g) (hr : g ≤ 1675/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.fitsPair W1664.witness W1675.witness 1664 1675 56429911 20424075 5000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W1664.holds W1675.holds Range.proven1610 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

end Bilayer.Wide
