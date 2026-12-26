module

public import Bilayer.LevelFive.Expense.Base

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Diagram.Slices.LevelFive
open Diagram.Compact Weighted Gates Overlap Stamp
open Wide7 (mask stock localData)

set_option maxRecDepth 1200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem bottom_marks : listPrice gateUnits watchPoints (localPlan ++ later 6 traces) = bottom := by
  exact eq_of_beq (by decide +kernel)

theorem local_ordinary : prices gateUnits localPlan = charges := by
  exact eq_of_beq (by decide +kernel)

theorem traces_ordinary : prices gateUnits traces = cuts := by
  exact eq_of_beq (by decide +kernel)

end Bilayer.Triplet.Cluster.Diagram.Slices.LevelFive
