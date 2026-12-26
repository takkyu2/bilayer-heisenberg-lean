module

public import Bilayer.Below.Short.Base

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Diagram.Slices.Small6.InnerFour
open Diagram.Compact Weighted Gates Overlap Stamp

set_option maxRecDepth 1200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem right_marks : listPrice units watchPoints edgeY = rightHand := by
  exact eq_of_beq (by decide +kernel)

theorem right_ordinary : prices units edgeY = rightFee := by
  exact eq_of_beq (by decide +kernel)

end Bilayer.Triplet.Cluster.Diagram.Slices.Small6.InnerFour
