module

public import Bilayer.Below.Short.Costs

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Diagram.Slices.Small6.InnerFour
open Diagram.Compact Weighted Gates Overlap

set_option maxRecDepth 1200000
set_option maxHeartbeats 0
set_option Elab.async false

/- A pairwise multiplication of the complete grid can exhaust memory.
The grid bound counts every possible rounding and subtracts only verified savings. -/
def provision : ℕ := 17681615700

def subtotalPlan := Gates.Deep.front units 5 left rightHand leftFee rightFee middleFee charges cuts
def upGrid := Gates.Deep.upper watchPoints left rightHand (left ++ rightHand ++ middle)
def downGrid := Gates.Deep.lower units watchPoints 5 left rightHand bottom

theorem checked_grid : Gates.Deep.checkGrid 6 mask subtotalPlan upGrid downGrid provision := by
  unfold Gates.Deep.checkGrid
  decide +kernel

theorem due_ok : Gates.due 6 mask
    (Gates.Deep.statement units watchPoints 5 left rightHand (left ++ rightHand ++ middle) bottom
      leftFee rightFee middleFee charges cuts) ≤ provision :=
  Gates.Deep.check_ok checked_grid

end Bilayer.Triplet.Cluster.Diagram.Slices.Small6.InnerFour
