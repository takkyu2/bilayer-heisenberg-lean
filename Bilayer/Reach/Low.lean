module

public import Bilayer.Quintic.Interval
public import Bilayer.Station.Energy98
public import Bilayer.Reach.W81
public import Bilayer.Reach.W82
public import Bilayer.Reach.W83
public import Bilayer.Reach.W85
public import Bilayer.Reach.W86
public import Bilayer.Reach.W88
public import Bilayer.Reach.W90
public import Bilayer.Reach.W92
public import Bilayer.Reach.W93
public import Bilayer.Reach.W94
public import Bilayer.Reach.W96
public import Bilayer.Reach.W98

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Reach
open Translation Response Bilayer.Order Bilayer.Dynamic


variable {g : ℝ} {ω : State}

set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

theorem band81 (hl : 81/1000 ≤ g) (hr : g ≤ 82/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.fitsPair W81.witness W82.witness 81 82 66209482 8343478 5000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W81.holds W82.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band82 (hl : 82/1000 ≤ g) (hr : g ≤ 83/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.fitsPair W82.witness W83.witness 82 83 66209482 8343478 5000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W82.holds W83.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band83 (hl : 83/1000 ≤ g) (hr : g ≤ 85/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.fitsPair W83.witness W85.witness 83 85 66209482 8343478 5000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W83.holds W85.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band85 (hl : 85/1000 ≤ g) (hr : g ≤ 86/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair W85.witness W86.witness 85 86 66209482 8343478 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W85.holds W86.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band86 (hl : 86/1000 ≤ g) (hr : g ≤ 88/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair W86.witness W88.witness 86 88 66209482 8343478 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W86.holds W88.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band88 (hl : 88/1000 ≤ g) (hr : g ≤ 90/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair W88.witness W90.witness 88 90 66209482 8343478 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W88.holds W90.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band90 (hl : 90/1000 ≤ g) (hr : g ≤ 92/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair W90.witness W92.witness 90 92 66209482 8343478 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W90.holds W92.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band92 (hl : 92/1000 ≤ g) (hr : g ≤ 93/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.fitsPair W92.witness W93.witness 92 93 66209482 8343478 100000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W92.holds W93.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band93 (hl : 93/1000 ≤ g) (hr : g ≤ 94/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.fitsPair W93.witness W94.witness 93 94 66209482 8343478 100000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W93.holds W94.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band94 (hl : 94/1000 ≤ g) (hr : g ≤ 96/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.fitsPair W94.witness W96.witness 94 96 66209482 8343478 100000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W94.holds W96.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band96 (hl : 96/1000 ≤ g) (hr : g ≤ 98/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.fitsPair W96.witness W98.witness 96 98 66209482 8343478 100000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W96.holds W98.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

end Bilayer.Reach
