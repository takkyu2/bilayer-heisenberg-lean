module

public import Bilayer.LevelFive.Forward.Proofs.Data01

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Stamp.LevelFive.Forward.Proofs
open Diagram Diagram.Compact Diagram.Weighted Packets.Folio
open Long (lo hi)

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem checked01 : group01.map (Packets.Folio.charge (reduced measure) 5 lo hi) = bill01 := by
  apply Packets.Folio.matched
  decide +kernel

end Bilayer.Triplet.Cluster.Stamp.LevelFive.Forward.Proofs
