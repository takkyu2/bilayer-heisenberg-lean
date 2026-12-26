module

public import Bilayer.Quintic.Interval
public import Bilayer.Station.Energy1677
public import Bilayer.Angular.W1653
public import Bilayer.Angular.W1655
public import Bilayer.Angular.W1666
public import Bilayer.Angular.W1675
public import Bilayer.Angular.W1681
public import Bilayer.Angular.W1688

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Angular
open Translation Response Bilayer.Order Bilayer.Dynamic


variable {g : ℝ} {ω : State}

set_option maxRecDepth 60000
set_option maxHeartbeats 83000000

theorem band1653 (hl : 1653/1000 ≤ g) (hr : g ≤ 1655/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.fitsPair W1653.witness W1655.witness 1653 1655 55668016 20887723 100000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W1653.holds W1655.holds Range.proven1677 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band1655 (hl : 1655/1000 ≤ g) (hr : g ≤ 1666/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair W1655.witness W1666.witness 1655 1666 55668016 20887723 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W1655.holds W1666.holds Range.proven1677 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band1666 (hl : 1666/1000 ≤ g) (hr : g ≤ 1675/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair W1666.witness W1675.witness 1666 1675 55668016 20887723 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W1666.holds W1675.holds Range.proven1677 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band1675 (hl : 1675/1000 ≤ g) (hr : g ≤ 1681/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.fitsPair W1675.witness W1681.witness 1675 1681 55668016 20887723 5000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W1675.holds W1681.holds Range.proven1677 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band1681 (hl : 1681/1000 ≤ g) (hr : g ≤ 1688/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.fitsPair W1681.witness W1688.witness 1681 1688 55668016 20887723 5000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W1681.holds W1688.holds Range.proven1677 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh


end Bilayer.Angular
