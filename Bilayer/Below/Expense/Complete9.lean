module

public import Bilayer.Gates.Complete
public import Bilayer.Below.Expense.Left
public import Bilayer.Below.Expense.Right
public import Bilayer.Below.Expense.Both
public import Bilayer.Below.Expense.Local
public import Bilayer.Below.Expense.Grid9

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Diagram.Slices.Below
open Diagram.Compact Weighted Gates Overlap Stamp
open Wide7 (stock localData)
open Later9 (mask)

set_option maxRecDepth 1200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rest9 : sumPlan gateUnits (reject 9 mask
    (Gates.Deep.schedule watchPoints 7 6 localData stock)) ≤ cap9 := by
  exact Gates.Deep.assemble_cost (s:=gateUnits) (L:=watchPoints)
    (X:=edgeX) (Y:=edgeY) (Z:=both) (k:=6) (F:=localData)
    left_marks right_marks both_marks bottom_marks left_ordinary right_ordinary both_ordinary
    local_ordinary traces_ordinary quoted9

end Bilayer.Triplet.Cluster.Diagram.Slices.Below
