module

public import Bilayer.LevelFive.Reverse.Rows

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Stamp.LevelFive.Reverse
open Diagram Diagram.Compact Diagram.Weighted
open Long (neg lo hi)

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem early1 : qualifies neg hi lo 1 = true := by decide +kernel

theorem early2 : qualifies neg hi lo 2 = true := by decide +kernel

theorem early3 : qualifies neg hi lo 3 = true := by decide +kernel

theorem early4 : qualifies neg hi lo 4 = true := by decide +kernel

end Bilayer.Triplet.Cluster.Stamp.LevelFive.Reverse
