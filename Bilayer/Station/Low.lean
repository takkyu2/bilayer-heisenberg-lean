module

public import Bilayer.Quintic.Interval
public import Bilayer.Station.Energy98
public import Bilayer.Station.W94
public import Bilayer.Station.W95
public import Bilayer.Station.W98
public import Bilayer.Station.W99
public import Bilayer.Station.W103
public import Bilayer.Station.W106
public import Bilayer.Station.W107
public import Bilayer.Station.W112

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Station
open Translation Response Bilayer.Order Bilayer.Dynamic


variable {g : ℝ} {ω : State}

set_option maxRecDepth 60000
set_option maxHeartbeats 83000000

theorem band94 (hl : 94/1000 ≤ g) (hr : g ≤ 95/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.fitsPair W94.witness W95.witness 94 95 66209482 8343478 5000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W94.holds W95.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band95 (hl : 95/1000 ≤ g) (hr : g ≤ 98/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.fitsPair W95.witness W98.witness 95 98 66209482 8343478 5000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W95.holds W98.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band98 (hl : 98/1000 ≤ g) (hr : g ≤ 99/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair W98.witness W99.witness 98 99 66209482 8343478 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W98.holds W99.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band99 (hl : 99/1000 ≤ g) (hr : g ≤ 103/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair W99.witness W103.witness 99 103 66209482 8343478 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W99.holds W103.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band103 (hl : 103/1000 ≤ g) (hr : g ≤ 106/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair W103.witness W106.witness 103 106 66209482 8343478 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W103.holds W106.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band106 (hl : 106/1000 ≤ g) (hr : g ≤ 107/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.fitsPair W106.witness W107.witness 106 107 66209482 8343478 100000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W106.holds W107.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band107 (hl : 107/1000 ≤ g) (hr : g ≤ 112/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.fitsPair W107.witness W112.witness 107 112 66209482 8343478 100000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W107.holds W112.holds Range.proven98 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh


end Bilayer.Station
