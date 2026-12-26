module

public import Bilayer.Quintic.Split
public import Bilayer.Flips.Low.FlatW24
public import Bilayer.Twelve.Low.FlatW25

@[expose] public section
noncomputable section

namespace Bilayer.Flips
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

set_option maxRecDepth 120000
set_option maxHeartbeats 320000000

theorem split24 : Quintic.splitFits 6 5 FlatW24.witness Twelve.FlatW25.witness
    24 25 66877850 5754500 5000 := by
  unfold Quintic.splitFits Quintic.splitTest Quintic.Quint.test Quintic.Quint.ok
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem block24 (hl : 24/1000 ≤ g) (hr : g ≤ 25/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have hh := Quintic.splitField FlatW24.holds Twelve.FlatW25.holds split24
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

end Bilayer.Flips
