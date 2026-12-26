module

public import Bilayer.Quintic.Weave
public import Bilayer.Triad.Weak
public import Bilayer.Triad.Low.FlatW25
public import Bilayer.Triad.Low.FlatW27
public import Bilayer.Twelve.Low.FlatW29

@[expose] public section
noncomputable section

namespace Bilayer.Triad
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

theorem section2475 (hl : 2475/100000 ≤ g) (hr : g ≤ 25/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector true 3 1 FlatW24.witness FlatW25.witness
      24 25 66877850 5754500 40000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [↓reduceIte]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=66877850) (t:=5754500)
    (fun hg => field_line hg) FlatW24.holds FlatW25.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem block25 (hl : 25/1000 ≤ g) (hr : g ≤ 27/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector false 1 0 FlatW25.witness FlatW27.witness
      25 27 66877850 5754500 40000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=66877850) (t:=5754500)
    (fun hg => field_line hg) FlatW25.holds FlatW27.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem block27 (hl : 27/1000 ≤ g) (hr : g ≤ 29/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector false 1 0 FlatW27.witness Twelve.FlatW29.witness
      27 29 66877850 5754500 40000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=66877850) (t:=5754500)
    (fun hg => field_line hg) FlatW27.holds Twelve.FlatW29.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem weak_middle (hl : 2475/100000 ≤ g) (hr : g ≤ 1821/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  rcases le_total g (25/1000) with h|h
  · exact section2475 hl h hω
  rcases le_total g (27/1000) with hu|hu
  · exact block25 h hu hω
  rcases le_total g (29/1000) with hv|hv
  · exact block27 hu hv hω
  exact middle_band (by linarith) hr hω

end Bilayer.Triad
