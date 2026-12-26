module

public import Bilayer.Quintic.Weave
public import Bilayer.Triad.Low.Solid22
public import Bilayer.Taper.FlatW23
public import Bilayer.Taper.Corner

@[expose] public section
noncomputable section

namespace Bilayer.Triad
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

theorem from22 (hl : 22/1000 ≤ g) (hr : g ≤ 23/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector false 1 0 Solid22.witness FlatW23.Weighted.witness
      22 23 66877850 5754500 5000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=66877850) (t:=5754500)
    (fun hg => field_line hg) Solid22.holds FlatW23.Weighted.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem plateau_outer (hl : 22/1000 ≤ g) (hr : g ≤ 18524/10000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  rcases le_total g (23/1000) with h|h
  · exact from22 hl h hω
  exact wings_outer (by linarith) hr hω

theorem plateau_ordered (hl : 22/1000 ≤ g) (hr : g ≤ 18524/10000) : g ∈ ordered :=
  ⟨by linarith, fun _ h => lt_of_lt_of_le (by norm_num) (plateau_outer hl hr h)⟩

end Bilayer.Triad
