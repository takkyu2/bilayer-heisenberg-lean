module

public import Bilayer.LevelFive.Forward.Proofs.Data27

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Stamp.LevelFive.Forward.Proofs
open Diagram Diagram.Compact Diagram.Weighted Packets.Folio
open Long (lo hi)

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem checked27 : group27.map (Packets.Folio.charge (reduced measure) 5 lo hi) = bill27 := by
  apply Packets.Folio.matched
  decide +kernel

end Bilayer.Triplet.Cluster.Stamp.LevelFive.Forward.Proofs
