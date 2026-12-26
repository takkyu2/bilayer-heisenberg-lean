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

theorem gathered_eq : gathered (prefixRows measure neg 5) = rows := by
  apply (eqRows_iff ..).mp
  decide +kernel

end Bilayer.Triplet.Cluster.Stamp.LevelFive.Reverse
