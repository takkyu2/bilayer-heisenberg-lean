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

theorem savings : Gates.Deep.saving 7 maskAfter (productList productFee upGrid downGrid) = retained := by
  decide +kernel

end Bilayer.Triplet.Cluster.Diagram.Slices.LevelFive
