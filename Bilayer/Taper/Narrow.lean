module

public import Bilayer.Quintic.Weave
public import Bilayer.Taper.Interval
public import Bilayer.Taper.Corner

@[expose] public section
noncomputable section

namespace Bilayer.Triad
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

theorem from24266 (hl : 24266/1000000 ≤ g) (hr : g ≤ 25/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.Oriented.fitsSector true 133 367 FlatW24.Credited.witness FlatW25.Weighted.witness
      24 25 66877850 5754500 40000 := by
    unfold Quintic.Oriented.fitsSector Quintic.Oriented.coneTest Quintic.Oriented.region
    simp only [↓reduceIte]
    unfold Quintic.Oriented.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Oriented.sector_interval (e:=66877850) (t:=5754500)
    (fun hg => field_line hg) FlatW24.Credited.holds FlatW25.Weighted.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem from27735 (hl : 27735/1000000 ≤ g) (hr : g ≤ 28/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.Oriented.fitsSector true 147 53 FlatW27.Credited.witness FlatW28.Weighted.witness
      27 28 66877850 5754500 100000 := by
    unfold Quintic.Oriented.fitsSector Quintic.Oriented.coneTest Quintic.Oriented.region
    simp only [↓reduceIte]
    unfold Quintic.Oriented.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Oriented.sector_interval (e:=66877850) (t:=5754500)
    (fun hg => field_line hg) FlatW27.Credited.holds FlatW28.Weighted.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem narrow_middle (hl : 24266/1000000 ≤ g) (hr : g ≤ 18398/10000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  rcases le_total g (25/1000) with h|h
  · exact from24266 hl h hω
  exact taper_middle (by linarith) hr hω

theorem narrow_inner (hl : 27735/1000000 ≤ g) (hr : g ≤ 18184/10000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  rcases le_total g (28/1000) with h|h
  · exact from27735 hl h hω
  exact taper_inner (by linarith) hr hω

end Bilayer.Triad
