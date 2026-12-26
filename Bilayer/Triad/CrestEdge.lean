module

public import Bilayer.Quintic.Weave
public import Bilayer.Taper.Interval
public import Bilayer.Triad.High.SlabW1856
public import Bilayer.Triad.High.SlabW1865

@[expose] public section
noncomputable section

namespace Bilayer.Triad
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

theorem crest1856_5000_ok : Quintic.Oriented.fitsSector false 1 0 SlabW1856.witness SlabW1865.witness
    1856 1865 52416435 23059368 5000 := by
  unfold Quintic.Oriented.fitsSector Quintic.Oriented.coneTest Quintic.Oriented.region
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold Quintic.Oriented.ok
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end Bilayer.Triad
