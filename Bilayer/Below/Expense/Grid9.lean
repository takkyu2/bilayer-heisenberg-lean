module

public import Bilayer.Gates.Complete
public import Bilayer.Below.Expense.Up
public import Bilayer.Below.Expense.Down
public import Bilayer.Below.Expense.Regular
public import Bilayer.Below.Tables.Later9Base

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Diagram.Slices.Below
open Diagram.Compact Weighted Gates Overlap Stamp
open Later9 (mask)

set_option maxRecDepth 1200000
set_option maxHeartbeats 0
set_option Elab.async false


def maskBeyond : ℕ := 68265666530599431363502320595195390078028062477658811026648694768139805821546948492386249410443472390996094030050169864743999202762860711447864716804278591144681332705923346175
def ordinary9 : ℕ := 6648889306
def retained9 : ℕ := 91566849132
def cap9 : ℕ := 11073347975

theorem front9 : due 9 mask subtotalPlan = ordinary9 := by decide +kernel

theorem after9 : Gates.Deep.remaining 9 mask subtotalPlan = maskBeyond := by decide +kernel

theorem savings9 : Gates.Deep.saving 9 maskBeyond (productList productFee upGrid downGrid) = retained9 := by
  decide +kernel

theorem quote9 : ordinary9 * unit + Gates.Deep.gross pre post + totalRound * unit ≤
    (cap9 + retained9) * unit := by decide +kernel

theorem check9 : Gates.Deep.checkGrid 9 mask subtotalPlan upGrid downGrid cap9 :=
  Gates.Deep.assemble_grid up_marks down_marks front9 after9 overhead savings9 quote9

theorem quoted9 : due 9 mask
    (Gates.Deep.statement gateUnits watchPoints 6 left rightHand
      (left ++ rightHand ++ middle) bottom leftFee rightFee middleFee charges cuts) ≤ cap9 :=
  Gates.Deep.check_ok check9

end Bilayer.Triplet.Cluster.Diagram.Slices.Below
