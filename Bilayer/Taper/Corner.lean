module

public import Bilayer.Quintic.Weave
public import Bilayer.Triad.Wings
public import Bilayer.Triad.Lower
public import Bilayer.Triad.Thick
public import Bilayer.Taper.FlatW24Credit
public import Bilayer.Taper.FlatW25
public import Bilayer.Taper.FlatW27Credit
public import Bilayer.Taper.FlatW28

@[expose] public section
noncomputable section

namespace Bilayer.Triad
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

theorem left2428 (hl : 2428/100000 ≤ g) (hr : g ≤ 25/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector true 7 18 FlatW24.Credited.witness FlatW25.Weighted.witness
      24 25 66877850 5754500 40000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [↓reduceIte]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=66877850) (t:=5754500)
    (fun hg => field_line hg) FlatW24.Credited.holds FlatW25.Weighted.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem left2775 (hl : 2775/100000 ≤ g) (hr : g ≤ 28/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector true 3 1 FlatW27.Credited.witness FlatW28.Weighted.witness
      27 28 66877850 5754500 100000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [↓reduceIte]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=66877850) (t:=5754500)
    (fun hg => field_line hg) FlatW27.Credited.holds FlatW28.Weighted.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem taper_middle (hl : 2428/100000 ≤ g) (hr : g ≤ 18398/10000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  rcases le_total g (25/1000) with h|h
  · exact left2428 hl h hω
  exact wings_middle (by linarith) hr hω

theorem taper_inner (hl : 2775/100000 ≤ g) (hr : g ≤ 18184/10000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  rcases le_total g (28/1000) with h|h
  · exact left2775 hl h hω
  rcases le_total g (1766/1000) with hu|hu
  · exact weak_inner (by linarith) hu hω
  exact ridge_inner (by linarith) hr hω

end Bilayer.Triad
