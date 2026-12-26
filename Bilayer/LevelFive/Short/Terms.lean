module

public import Bilayer.LevelFive.Short.Costs

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Diagram.Slices.Small6.Pocket
open Diagram.Compact Weighted Gates Overlap

set_option maxRecDepth 1200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem due_ok : Gates.due 6 mask
    (Gates.statement units 5 left rightHand (left ++ rightHand ++ middle) bottom
      leftFee rightFee middleFee charges cuts) ≤ rejected := by
  decide +kernel

end Bilayer.Triplet.Cluster.Diagram.Slices.Small6.Pocket
