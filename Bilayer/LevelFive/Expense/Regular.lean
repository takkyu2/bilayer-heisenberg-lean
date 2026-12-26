module

public import Bilayer.LevelFive.Expense.Base

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Diagram.Slices.LevelFive
open Diagram.Compact Weighted Gates Overlap
open Wide7 (mask stock localData)

set_option maxRecDepth 1200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem front_due : due 7 mask subtotalPlan = ordinary := by decide +kernel

theorem mask_after : Gates.Deep.remaining 7 mask subtotalPlan = maskAfter := by decide +kernel

theorem overhead : (Gates.Deep.flat upGrid).length*(Gates.Deep.flat downGrid).length = totalRound := by
  decide +kernel

end Bilayer.Triplet.Cluster.Diagram.Slices.LevelFive
