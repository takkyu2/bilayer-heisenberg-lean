module

public import Bilayer.Gates.Complete
public import Bilayer.LevelFive.Expense.Up
public import Bilayer.LevelFive.Expense.Down
public import Bilayer.LevelFive.Expense.Regular
public import Bilayer.LevelFive.Expense.Saving

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Diagram.Slices.LevelFive
open Diagram.Compact Weighted Gates Overlap Stamp
open Wide7 (mask stock localData)

set_option maxRecDepth 1200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem quote_ok : ordinary * unit + Gates.Deep.gross pre post + totalRound * unit ≤
    (LevelFive.cap + retained) * unit := by
  decide +kernel

theorem check : Gates.Deep.checkGrid 7 mask subtotalPlan upGrid downGrid LevelFive.cap :=
  Gates.Deep.assemble_grid up_marks down_marks front_due mask_after overhead savings quote_ok

theorem quoted : due 7 mask
    (Gates.Deep.statement gateUnits watchPoints 6 left rightHand
      (left ++ rightHand ++ middle) bottom leftFee rightFee middleFee charges cuts) ≤ LevelFive.cap :=
  Gates.Deep.check_ok check

end Bilayer.Triplet.Cluster.Diagram.Slices.LevelFive
