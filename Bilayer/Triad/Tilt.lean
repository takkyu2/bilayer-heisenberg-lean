module

public import Bilayer.Quintic.Weave
public import Bilayer.Triad.Complete
public import Bilayer.Triad.Low.FlatW29
public import Bilayer.Triad.Low.FlatW32

@[expose] public section
noncomputable section

namespace Bilayer.Triad
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

theorem block29 (hl : 29/1000 ≤ g) (hr : g ≤ 32/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector false 1 0 FlatW29.witness FlatW32.witness
      29 32 66877850 5754500 100000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=66877850) (t:=5754500)
    (fun hg => field_line hg) FlatW29.holds FlatW32.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem block32 (hl : 32/1000 ≤ g) (hr : g ≤ 33/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector false 1 0 FlatW32.witness Twelve.FlatW33.witness
      32 33 66877850 5754500 100000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=66877850) (t:=5754500)
    (fun hg => field_line hg) FlatW32.holds Twelve.FlatW33.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem lower_inner (hl : 29/1000 ≤ g) (hr : g ≤ 1766/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  rcases le_total g (32/1000) with h|h
  · exact block29 hl h hω
  rcases le_total g (33/1000) with hu|hu
  · exact block32 h hu hω
  exact inner_band (by linarith) hr hω

end Bilayer.Triad
