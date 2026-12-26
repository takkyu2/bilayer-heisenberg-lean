module

public import Bilayer.Quintic.Interval
public import Bilayer.Range.Energy190
public import Bilayer.Wide.W100
public import Bilayer.Wide.W101
public import Bilayer.Wide.W104
public import Bilayer.Wide.W105
public import Bilayer.Wide.W112
public import Bilayer.Wide.W119
public import Bilayer.Wide.W134

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Wide
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

set_option maxRecDepth 60000
set_option maxHeartbeats 83000000

theorem band100 (hl : 100/1000 ≤ g) (hr : g ≤ 101/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.fitsPair W100.witness W101.witness 100 101 66081235 9237784 5000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W100.holds W101.holds Range.proven190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band101 (hl : 101/1000 ≤ g) (hr : g ≤ 104/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.fitsPair W101.witness W104.witness 101 104 66081235 9237784 5000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W101.holds W104.holds Range.proven190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band104 (hl : 104/1000 ≤ g) (hr : g ≤ 105/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair W104.witness W105.witness 104 105 66081235 9237784 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W104.holds W105.holds Range.proven190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band105 (hl : 105/1000 ≤ g) (hr : g ≤ 112/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair W105.witness W112.witness 105 112 66081235 9237784 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W105.holds W112.holds Range.proven190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band112 (hl : 112/1000 ≤ g) (hr : g ≤ 119/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.fitsPair W112.witness W119.witness 112 119 66081235 9237784 100000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W112.holds W119.holds Range.proven190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band119 (hl : 119/1000 ≤ g) (hr : g ≤ 134/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.fitsPair W119.witness W134.witness 119 134 66081235 9237784 100000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W119.holds W134.holds Range.proven190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

end Bilayer.Wide
