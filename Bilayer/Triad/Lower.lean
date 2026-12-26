module

public import Bilayer.Quintic.Weave
public import Bilayer.Triad.Tilt
public import Bilayer.Triad.Low.FlatW27
public import Bilayer.Triad.Low.FlatW28
public import Bilayer.Triad.Low.FlatW30

@[expose] public section
noncomputable section

namespace Bilayer.Triad
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

theorem section2792 (hl : 2792/100000 ≤ g) (hr : g ≤ 28/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector true 23 2 FlatW27.witness FlatW28.witness
      27 28 66877850 5754500 100000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [↓reduceIte]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=66877850) (t:=5754500)
    (fun hg => field_line hg) FlatW27.holds FlatW28.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem begin28 (hl : 28/1000 ≤ g) (hr : g ≤ 285/10000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector false 1 1 FlatW28.witness FlatW29.witness
      28 29 66877850 5754500 100000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [Bool.false_eq_true, ↓reduceIte, show (1:ℤ) ≠ 0 by decide]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=66877850) (t:=5754500)
    (fun hg => field_line hg) FlatW28.holds FlatW29.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem end28 (hl : 285/10000 ≤ g) (hr : g ≤ 29/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector true 1 1 FlatW28.witness FlatW29.witness
      28 29 66877850 5754500 100000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [↓reduceIte]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=66877850) (t:=5754500)
    (fun hg => field_line hg) FlatW28.holds FlatW29.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem block30 (hl : 30/1000 ≤ g) (hr : g ≤ 32/1000) (hω : Bulk g ω) :
    1/800 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector false 1 0 FlatW30.witness FlatW32.witness
      30 32 66877850 5754500 125000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=66877850) (t:=5754500)
    (fun hg => field_line hg) FlatW30.holds FlatW32.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem weak_inner (hl : 2792/100000 ≤ g) (hr : g ≤ 1766/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  rcases le_total g (28/1000) with h|h
  · exact section2792 hl h hω
  rcases le_total g (285/10000) with hu|hu
  · exact begin28 h hu hω
  rcases le_total g (29/1000) with hv|hv
  · exact end28 hu hv hω
  exact lower_inner hv hr hω

end Bilayer.Triad
