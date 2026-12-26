module

public import Bilayer.LevelFive.Reverse.Proofs.Data14

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Stamp.LevelFive.Reverse.Proofs
open Diagram Diagram.Compact Diagram.Weighted Packets.Folio
open Long (lo hi)

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem checked14 : group14.map (Packets.Folio.charge (reduced measure) 5 hi lo) = bill14 := by
  apply Packets.Folio.matched
  decide +kernel

end Bilayer.Triplet.Cluster.Stamp.LevelFive.Reverse.Proofs
