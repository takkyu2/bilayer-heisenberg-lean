module

public import Bilayer.Quintic.Weave
public import Bilayer.Triad.Complete
public import Bilayer.Triad.Low.FlatW22
public import Bilayer.Triad.Low.FlatW23
public import Bilayer.Triad.Low.FlatW24

@[expose] public section
noncomputable section

namespace Bilayer.Triad
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

theorem section228 (hl : 228/10000 ≤ g) (hr : g ≤ 23/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector true 4 1 FlatW22.witness FlatW23.witness
      22 23 66877850 5754500 5000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [↓reduceIte]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=66877850) (t:=5754500)
    (fun hg => field_line hg) FlatW22.holds FlatW23.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem block23 (hl : 23/1000 ≤ g) (hr : g ≤ 24/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector false 1 0 FlatW23.witness FlatW24.witness
      23 24 66877850 5754500 5000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=66877850) (t:=5754500)
    (fun hg => field_line hg) FlatW23.holds FlatW24.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem weak_outer (hl : 228/10000 ≤ g) (hr : g ≤ 1830/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  rcases le_total g (23/1000) with h|h
  · exact section228 hl h hω
  rcases le_total g (24/1000) with hu|hu
  · exact block23 h hu hω
  exact outer_band hu hr hω

end Bilayer.Triad
