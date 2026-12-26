module

public import Bilayer.Quintic.Weave
public import Bilayer.Triad.Flat
public import Bilayer.Triad.Ridge

@[expose] public section
noncomputable section

namespace Bilayer.Triad
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

theorem wings_outer (hl : 228/10000 ≤ g) (hr : g ≤ 18524/10000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  rcases le_total g (24/1000) with h|h
  · exact weak_outer hl (by linarith) hω
  exact ridge_outer h hr hω

theorem wings_middle (hl : 2475/100000 ≤ g) (hr : g ≤ 18398/10000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  rcases le_total g (281/10000) with h|h
  · exact weak_middle hl (by linarith) hω
  exact ridge_middle h hr hω

theorem wings_ordered (hl : 228/10000 ≤ g) (hr : g ≤ 18524/10000) : g ∈ ordered :=
  ⟨by linarith, fun _ h => lt_of_lt_of_le (by norm_num) (wings_outer hl hr h)⟩

end Bilayer.Triad
