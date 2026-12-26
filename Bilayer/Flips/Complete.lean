module

public import Bilayer.Twelve.Complete
public import Bilayer.Flips.High
public import Bilayer.Flips.Low

@[expose] public section
noncomputable section

namespace Bilayer.Flips
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

theorem middle_band (hl : 29/1000 ≤ g) (hr : g ≤ 1800/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  rcases le_total g (1775/1000) with h|h
  · exact Twelve.middle_band hl (by linarith) hω
  exact block1775 h hr hω

theorem outer_band (hl : 24/1000 ≤ g) (hr : g ≤ 1811/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  rcases le_total g (25/1000) with h0|h0
  · exact block24 hl h0 hω
  rcases le_total g (1800/1000) with h|h
  · exact Twelve.outer_band h0 h hω
  exact le_trans (by norm_num) (block1800 h hr hω)

theorem band_ordered (hl : 24/1000 ≤ g) (hr : g ≤ 1811/1000) : g ∈ ordered :=
  ⟨by linarith, fun _ h => lt_of_lt_of_le (by norm_num) (outer_band hl hr h)⟩

end Bilayer.Flips
