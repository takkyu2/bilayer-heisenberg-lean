module

public import Bilayer.Below.Short.Base

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Diagram.Slices.Small6.InnerFour
open Diagram.Compact Weighted Gates Overlap Stamp

set_option maxRecDepth 1200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem both_marks : listPrice units watchPoints both = middle := by
  exact eq_of_beq (by decide +kernel)

theorem both_ordinary : prices units both = middleFee := by
  exact eq_of_beq (by decide +kernel)

end Bilayer.Triplet.Cluster.Diagram.Slices.Small6.InnerFour
