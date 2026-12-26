module

public import Bilayer.Flips.Complete
public import Bilayer.Triad.High.SlabW1801
public import Bilayer.Triad.High.SlabW1814
public import Bilayer.Triad.High.SlabW1821
public import Bilayer.Triad.High.SlabW1830

@[expose] public section
noncomputable section

namespace Bilayer.Triad
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

theorem block1800 (hl : 1800/1000 ≤ g) (hr : g ≤ 1801/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair Flips.SlabW1800.witness SlabW1801.witness 1800 1801 53328536 22529489 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.ladder_interval (e:=53328536) (t:=22529489)
    (fun hg => SquareBand.Input.Spur.line hg) Flips.SlabW1800.holds SlabW1801.holds h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem block1801 (hl : 1801/1000 ≤ g) (hr : g ≤ 1814/1000) (hω : Bulk g ω) :
    60000/100000000 ≤ bragg ω := by
  have h : Quintic.fitsPair SlabW1801.witness SlabW1814.witness 1801 1814 53328536 22529489 60000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.ladder_interval (e:=53328536) (t:=22529489)
    (fun hg => SquareBand.Input.Spur.line hg) SlabW1801.holds SlabW1814.holds h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem block1814 (hl : 1814/1000 ≤ g) (hr : g ≤ 1821/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair SlabW1814.witness SlabW1821.witness 1814 1821 53328536 22529489 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.ladder_interval (e:=53328536) (t:=22529489)
    (fun hg => SquareBand.Input.Spur.line hg) SlabW1814.holds SlabW1821.holds h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem block1821 (hl : 1821/1000 ≤ g) (hr : g ≤ 1830/1000) (hω : Bulk g ω) :
    1/10000 ≤ bragg ω := by
  have h : Quintic.fitsPair SlabW1821.witness SlabW1830.witness 1821 1830 53328536 22529489 10000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.ladder_interval (e:=53328536) (t:=22529489)
    (fun hg => SquareBand.Input.Spur.line hg) SlabW1821.holds SlabW1830.holds h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

end Bilayer.Triad
