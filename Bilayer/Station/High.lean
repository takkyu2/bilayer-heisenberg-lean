module

public import Bilayer.Quintic.Interval
public import Bilayer.Station.Energy1677
public import Bilayer.Station.W1644
public import Bilayer.Station.W1653
public import Bilayer.Station.W1664
public import Bilayer.Station.W1673
public import Bilayer.Station.W1680
public import Bilayer.Station.W1686

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Station
open Translation Response Bilayer.Order Bilayer.Dynamic


variable {g : ℝ} {ω : State}

set_option maxRecDepth 60000
set_option maxHeartbeats 83000000

theorem band1644 (hl : 1644/1000 ≤ g) (hr : g ≤ 1653/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.fitsPair W1644.witness W1653.witness 1644 1653 55668016 20887723 100000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W1644.holds W1653.holds Range.proven1677 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band1653 (hl : 1653/1000 ≤ g) (hr : g ≤ 1664/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair W1653.witness W1664.witness 1653 1664 55668016 20887723 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W1653.holds W1664.holds Range.proven1677 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band1664 (hl : 1664/1000 ≤ g) (hr : g ≤ 1673/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair W1664.witness W1673.witness 1664 1673 55668016 20887723 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W1664.holds W1673.holds Range.proven1677 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band1673 (hl : 1673/1000 ≤ g) (hr : g ≤ 1680/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.fitsPair W1673.witness W1680.witness 1673 1680 55668016 20887723 5000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W1673.holds W1680.holds Range.proven1677 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band1680 (hl : 1680/1000 ≤ g) (hr : g ≤ 1686/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.fitsPair W1680.witness W1686.witness 1680 1686 55668016 20887723 5000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W1680.holds W1686.holds Range.proven1677 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh


end Bilayer.Station
