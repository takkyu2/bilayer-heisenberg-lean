module

public import Bilayer.LevelFive.Reverse.Proofs.AllData

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Stamp.LevelFive.Reverse.Proofs
open Diagram Diagram.Compact Diagram.Weighted Packets.Folio
open Long (lo hi)

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem settled : Packets.Folio.passes hi lo prices coupon = true := by
  decide +kernel

end Bilayer.Triplet.Cluster.Stamp.LevelFive.Reverse.Proofs
