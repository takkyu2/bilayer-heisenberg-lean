module

public import Bilayer.LevelFive.Reverse.Proofs.Before
public import Bilayer.LevelFive.Reverse.Proofs.After
public import Bilayer.Contour.Reverse.Proofs.Wiring

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Stamp.LevelFive.Reverse.Proofs
open Diagram Diagram.Compact Diagram.Weighted Packets.Folio
open Long (lo hi)

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem routed : Packets.Folio.same (Loops.groups (Loops.sortedRows rows)) batches = true :=
  reroute convert Contour.Reverse.Proofs.routed before after

end Bilayer.Triplet.Cluster.Stamp.LevelFive.Reverse.Proofs
