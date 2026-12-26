module

public import Bilayer.Field.Complete
public import Bilayer.Twelve.Low.FlatW25
public import Bilayer.Twelve.Low.FlatW26
public import Bilayer.Twelve.Low.FlatW27
public import Bilayer.Twelve.Low.FlatW29
public import Bilayer.Twelve.Low.FlatW33
public import Bilayer.Twelve.Low.FlatW38
public import Bilayer.Twelve.Low.FlatW51

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Twelve
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

set_option maxRecDepth 90000
set_option maxHeartbeats 200000000

theorem block25 (hl : 25/1000 ≤ g) (hr : g ≤ 26/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.fitsPair FlatW25.witness FlatW26.witness 25 26 66877850 5754500 5000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.field_interval FlatW25.holds FlatW26.holds h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem block26 (hl : 26/1000 ≤ g) (hr : g ≤ 27/1000) (hω : Bulk g ω) :
    1/8000 ≤ bragg ω := by
  have h : Quintic.fitsPair FlatW26.witness FlatW27.witness 26 27 66877850 5754500 12500 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.field_interval FlatW26.holds FlatW27.holds h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem block27 (hl : 27/1000 ≤ g) (hr : g ≤ 29/1000) (hω : Bulk g ω) :
    1/4000 ≤ bragg ω := by
  have h : Quintic.fitsPair FlatW27.witness FlatW29.witness 27 29 66877850 5754500 25000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.field_interval FlatW27.holds FlatW29.holds h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem block29 (hl : 29/1000 ≤ g) (hr : g ≤ 33/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair FlatW29.witness FlatW33.witness 29 33 66877850 5754500 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.field_interval FlatW29.holds FlatW33.holds h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem block33 (hl : 33/1000 ≤ g) (hr : g ≤ 38/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.fitsPair FlatW33.witness FlatW38.witness 33 38 66877850 5754500 100000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.field_interval FlatW33.holds FlatW38.holds h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem block38 (hl : 38/1000 ≤ g) (hr : g ≤ 51/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.fitsPair FlatW38.witness FlatW51.witness 38 51 66877850 5754500 100000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.field_interval FlatW38.holds FlatW51.holds h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

end Bilayer.Twelve
