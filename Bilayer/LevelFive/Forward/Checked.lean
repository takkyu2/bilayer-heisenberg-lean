module

public import Bilayer.LevelFive.Forward.Proofs.Wiring
public import Bilayer.LevelFive.Forward.Proofs.Balance
public import Bilayer.LevelFive.Forward.Proofs.Combined

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Stamp.LevelFive.Forward
open Diagram Diagram.Compact Diagram.Weighted Packets.Folio
open Long (lo hi)

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem score : Packets.checkTerms (reduced measure) 5 lo hi
    (Loops.groups (Loops.sortedRows rows)) coupon = true :=
  Packets.Folio.certified Proofs.routed Proofs.charged Proofs.settled

end Bilayer.Triplet.Cluster.Stamp.LevelFive.Forward
