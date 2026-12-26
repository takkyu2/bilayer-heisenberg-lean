module

public import Bilayer.LevelFive.Forward.Rows

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Stamp.LevelFive.Forward
open Diagram Diagram.Compact Diagram.Weighted
open Long (pos lo hi)

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem early1 : qualifies pos lo hi 1 = true := by decide +kernel

theorem early2 : qualifies pos lo hi 2 = true := by decide +kernel

theorem early3 : qualifies pos lo hi 3 = true := by decide +kernel

theorem early4 : qualifies pos lo hi 4 = true := by decide +kernel

end Bilayer.Triplet.Cluster.Stamp.LevelFive.Forward
