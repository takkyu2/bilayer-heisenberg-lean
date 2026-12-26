module

public import Bilayer.Gates.Complete
public import Bilayer.LevelFive.Short.Left
public import Bilayer.LevelFive.Short.Right
public import Bilayer.LevelFive.Short.Both
public import Bilayer.LevelFive.Short.Local
public import Bilayer.LevelFive.Short.Terms

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Diagram.Slices.Small6.Pocket
open Diagram.Compact Weighted Gates Overlap Stamp

set_option maxRecDepth 1200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rest : sumPlan units (reject 6 mask
    (Gates.schedule watchPoints 6 5 localData stock)) ≤ rejected := by
  exact Gates.assemble_cost (s:=units) (L:=watchPoints)
    (X:=edgeX) (Y:=edgeY) (Z:=both) (k:=5) (F:=localData)
    left_marks right_marks both_marks bottom_marks left_ordinary right_ordinary both_ordinary
    local_ordinary traces_ordinary due_ok

end Bilayer.Triplet.Cluster.Diagram.Slices.Small6.Pocket
