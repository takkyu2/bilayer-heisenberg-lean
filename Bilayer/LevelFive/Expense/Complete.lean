module

public import Bilayer.Gates.Complete
public import Bilayer.LevelFive.Expense.Left
public import Bilayer.LevelFive.Expense.Right
public import Bilayer.LevelFive.Expense.Both
public import Bilayer.LevelFive.Expense.Local
public import Bilayer.LevelFive.Expense.Grid

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Diagram.Slices.LevelFive
open Diagram.Compact Weighted Gates Overlap Stamp
open Wide7 (mask stock localData)

set_option maxRecDepth 1200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rest : sumPlan gateUnits (reject 7 mask
    (Gates.Deep.schedule watchPoints 7 6 localData stock)) ≤ LevelFive.cap := by
  exact Gates.Deep.assemble_cost (s:=gateUnits) (L:=watchPoints)
    (X:=edgeX) (Y:=edgeY) (Z:=both) (k:=6) (F:=localData)
    left_marks right_marks both_marks bottom_marks left_ordinary right_ordinary both_ordinary
    local_ordinary traces_ordinary quoted

end Bilayer.Triplet.Cluster.Diagram.Slices.LevelFive
