module

public import Bilayer.Quintic.Interval
public import Bilayer.Station.Energy98
public import Bilayer.Angular.W85
public import Bilayer.Angular.W86
public import Bilayer.Angular.W87
public import Bilayer.Angular.W89
public import Bilayer.Angular.W90
public import Bilayer.Angular.W91
public import Bilayer.Angular.W94
public import Bilayer.Angular.W98
public import Bilayer.Angular.W99
public import Bilayer.Angular.W101
public import Bilayer.Angular.W106

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Angular
open Translation Response Bilayer.Order Bilayer.Dynamic


variable {g : ℝ} {ω : State}

set_option maxRecDepth 60000
set_option maxHeartbeats 83000000

theorem band85 (hl : 85/1000 ≤ g) (hr : g ≤ 86/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.fitsPair W85.witness W86.witness 85 86 66209482 8343478 5000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W85.holds W86.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band86 (hl : 86/1000 ≤ g) (hr : g ≤ 87/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.fitsPair W86.witness W87.witness 86 87 66209482 8343478 5000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W86.holds W87.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band87 (hl : 87/1000 ≤ g) (hr : g ≤ 89/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.fitsPair W87.witness W89.witness 87 89 66209482 8343478 5000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W87.holds W89.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band89 (hl : 89/1000 ≤ g) (hr : g ≤ 90/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.fitsPair W89.witness W90.witness 89 90 66209482 8343478 5000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W89.holds W90.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band90 (hl : 90/1000 ≤ g) (hr : g ≤ 91/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair W90.witness W91.witness 90 91 66209482 8343478 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W90.holds W91.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band91 (hl : 91/1000 ≤ g) (hr : g ≤ 94/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair W91.witness W94.witness 91 94 66209482 8343478 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W91.holds W94.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band94 (hl : 94/1000 ≤ g) (hr : g ≤ 98/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair W94.witness W98.witness 94 98 66209482 8343478 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W94.holds W98.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band98 (hl : 98/1000 ≤ g) (hr : g ≤ 99/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.fitsPair W98.witness W99.witness 98 99 66209482 8343478 100000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W98.holds W99.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band99 (hl : 99/1000 ≤ g) (hr : g ≤ 101/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.fitsPair W99.witness W101.witness 99 101 66209482 8343478 100000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W99.holds W101.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band101 (hl : 101/1000 ≤ g) (hr : g ≤ 106/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.fitsPair W101.witness W106.witness 101 106 66209482 8343478 100000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W101.holds W106.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh


end Bilayer.Angular
