module

public import Bilayer.Quintic.Weave
public import Bilayer.Taper.One
public import Bilayer.Taper.Solid22
public import Bilayer.Triad.Plateau

@[expose] public section
noncomputable section

namespace Bilayer.Triad
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

theorem from21948 (hl : 21948/1000000 ≤ g) (hr : g ≤ 22/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.Oriented.rightTest 237 13 Solid22.Weighted.witness
      21 22 66877850 5754500 5000 := by
    unfold Quintic.Oriented.rightTest Quintic.Oriented.coneTest Quintic.Oriented.region
    simp only [↓reduceIte]
    unfold Quintic.Oriented.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Oriented.right_interval (e:=66877850) (t:=5754500)
    (fun hg => field_line hg) Solid22.Weighted.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem narrow_outer (hl : 21948/1000000 ≤ g) (hr : g ≤ 18524/10000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  rcases le_total g (22/1000) with h|h
  · exact from21948 hl h hω
  exact plateau_outer h hr hω

theorem narrow_ordered (hl : 21948/1000000 ≤ g) (hr : g ≤ 18524/10000) : g ∈ ordered :=
  ⟨by linarith, fun _ h => lt_of_lt_of_le (by norm_num) (narrow_outer hl hr h)⟩

end Bilayer.Triad
