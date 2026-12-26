module

public import Bilayer.Field.Complete
public import Bilayer.Ladder.Interval
public import Bilayer.Ladder.Data.RailsLower
public import Bilayer.Ladder.Data.SpurLower
public import Bilayer.Twelve.High.SlabW1661
public import Bilayer.Twelve.High.SlabW1766
public import Bilayer.Twelve.High.SlabW1786
public import Bilayer.Twelve.High.SlabW1798
public import Bilayer.Twelve.High.SlabW1800

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Twelve
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

set_option maxRecDepth 90000
set_option maxHeartbeats 200000000

theorem block1661 (hl : 1661/1000 ≤ g) (hr : g ≤ 1766/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.fitsPair SlabW1661.witness SlabW1766.witness 1661 1766 53658568 22341400 100000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.ladder_interval (e:=53658568) (t:=22341400)
    (fun hg => SquareBand.Input.Rails.line hg) SlabW1661.holds SlabW1766.holds h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem block1766 (hl : 1766/1000 ≤ g) (hr : g ≤ 1786/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair SlabW1766.witness SlabW1786.witness 1766 1786 53658568 22341400 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.ladder_interval (e:=53658568) (t:=22341400)
    (fun hg => SquareBand.Input.Rails.line hg) SlabW1766.holds SlabW1786.holds h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem block1786 (hl : 1786/1000 ≤ g) (hr : g ≤ 1798/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.fitsPair SlabW1786.witness SlabW1798.witness 1786 1798 53658568 22341400 5000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.ladder_interval (e:=53658568) (t:=22341400)
    (fun hg => SquareBand.Input.Rails.line hg) SlabW1786.holds SlabW1798.holds h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem block1798 (hl : 1798/1000 ≤ g) (hr : g ≤ 1800/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.fitsPair SlabW1798.witness SlabW1800.witness 1798 1800 53328536 22529489 5000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.ladder_interval (e:=53328536) (t:=22529489)
    (fun hg => SquareBand.Input.Spur.line hg) SlabW1798.holds SlabW1800.holds h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

end Bilayer.Twelve
