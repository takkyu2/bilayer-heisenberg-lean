module

public import Bilayer.Field.Complete
public import Bilayer.Ladder.Interval
public import Bilayer.Ladder.Data.RailsLower
public import Bilayer.Ladder.Data.SpurLower
public import Bilayer.Flips.High.SlabW1775
public import Bilayer.Flips.High.SlabW1800
public import Bilayer.Flips.High.SlabW1811

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Flips
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

set_option maxRecDepth 90000
set_option maxHeartbeats 200000000

theorem block1775 (hl : 1775/1000 ≤ g) (hr : g ≤ 1800/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair SlabW1775.witness SlabW1800.witness 1775 1800 53328536 22529489 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.ladder_interval (e:=53328536) (t:=22529489)
    (fun hg => SquareBand.Input.Spur.line hg) SlabW1775.holds SlabW1800.holds h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem block1800 (hl : 1800/1000 ≤ g) (hr : g ≤ 1811/1000) (hω : Bulk g ω) :
    1/10000 ≤ bragg ω := by
  have h : Quintic.fitsPair SlabW1800.witness SlabW1811.witness 1800 1811 53328536 22529489 10000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.ladder_interval (e:=53328536) (t:=22529489)
    (fun hg => SquareBand.Input.Spur.line hg) SlabW1800.holds SlabW1811.holds h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

end Bilayer.Flips
