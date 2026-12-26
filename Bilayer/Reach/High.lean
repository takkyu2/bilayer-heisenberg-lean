module

public import Bilayer.Quintic.Interval
public import Bilayer.Station.Energy1677
public import Bilayer.Reach.W1655
public import Bilayer.Reach.W1660
public import Bilayer.Reach.W1661
public import Bilayer.Reach.W1662
public import Bilayer.Reach.W1668
public import Bilayer.Reach.W1675
public import Bilayer.Reach.W1680
public import Bilayer.Reach.W1682
public import Bilayer.Reach.W1688
public import Bilayer.Reach.W1692

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Reach
open Translation Response Bilayer.Order Bilayer.Dynamic


variable {g : ℝ} {ω : State}

set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

theorem band1655 (hl : 1655/1000 ≤ g) (hr : g ≤ 1660/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.fitsPair W1655.witness W1660.witness 1655 1660 55668016 20887723 100000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W1655.holds W1660.holds Range.proven1677 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band1660 (hl : 1660/1000 ≤ g) (hr : g ≤ 1661/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.fitsPair W1660.witness W1661.witness 1660 1661 55668016 20887723 100000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W1660.holds W1661.holds Range.proven1677 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band1661 (hl : 1661/1000 ≤ g) (hr : g ≤ 1662/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair W1661.witness W1662.witness 1661 1662 55668016 20887723 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W1661.holds W1662.holds Range.proven1677 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band1662 (hl : 1662/1000 ≤ g) (hr : g ≤ 1668/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair W1662.witness W1668.witness 1662 1668 55668016 20887723 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W1662.holds W1668.holds Range.proven1677 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band1668 (hl : 1668/1000 ≤ g) (hr : g ≤ 1675/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair W1668.witness W1675.witness 1668 1675 55668016 20887723 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W1668.holds W1675.holds Range.proven1677 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band1675 (hl : 1675/1000 ≤ g) (hr : g ≤ 1680/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair W1675.witness W1680.witness 1675 1680 55668016 20887723 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W1675.holds W1680.holds Range.proven1677 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band1680 (hl : 1680/1000 ≤ g) (hr : g ≤ 1682/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.fitsPair W1680.witness W1682.witness 1680 1682 55668016 20887723 5000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W1680.holds W1682.holds Range.proven1677 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band1682 (hl : 1682/1000 ≤ g) (hr : g ≤ 1688/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.fitsPair W1682.witness W1688.witness 1682 1688 55668016 20887723 5000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W1682.holds W1688.holds Range.proven1677 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band1688 (hl : 1688/1000 ≤ g) (hr : g ≤ 1692/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.fitsPair W1688.witness W1692.witness 1688 1692 55668016 20887723 5000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W1688.holds W1692.holds Range.proven1677 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

end Bilayer.Reach
