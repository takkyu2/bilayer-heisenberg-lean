module

public import Bilayer.Contour.Forward.Rows
public import Bilayer.Contour.Forward.Proofs.AllData

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Stamp.Contour.Forward.Proofs
open Diagram Diagram.Compact Diagram.Weighted Packets.Folio
open Long (lo hi)

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem routed : Packets.Folio.same (Loops.groups (Loops.sortedRows rows)) batches = true := by
  decide +kernel

end Bilayer.Triplet.Cluster.Stamp.Contour.Forward.Proofs
