module

public import Bilayer.LevelFive.Reverse.Proofs.Check00
public import Bilayer.LevelFive.Reverse.Proofs.Check01
public import Bilayer.LevelFive.Reverse.Proofs.Check02
public import Bilayer.LevelFive.Reverse.Proofs.Check03
public import Bilayer.LevelFive.Reverse.Proofs.Check04
public import Bilayer.LevelFive.Reverse.Proofs.Check05
public import Bilayer.LevelFive.Reverse.Proofs.Check06
public import Bilayer.LevelFive.Reverse.Proofs.Check07
public import Bilayer.LevelFive.Reverse.Proofs.Check08
public import Bilayer.LevelFive.Reverse.Proofs.Check09
public import Bilayer.LevelFive.Reverse.Proofs.Check10
public import Bilayer.LevelFive.Reverse.Proofs.Check11
public import Bilayer.LevelFive.Reverse.Proofs.Check12
public import Bilayer.LevelFive.Reverse.Proofs.Check13
public import Bilayer.LevelFive.Reverse.Proofs.Check14
public import Bilayer.LevelFive.Reverse.Proofs.Check15
public import Bilayer.LevelFive.Reverse.Proofs.Check16
public import Bilayer.LevelFive.Reverse.Proofs.Check17
public import Bilayer.LevelFive.Reverse.Proofs.Check18
public import Bilayer.LevelFive.Reverse.Proofs.Check19
public import Bilayer.LevelFive.Reverse.Proofs.Check20
public import Bilayer.LevelFive.Reverse.Proofs.Check21
public import Bilayer.LevelFive.Reverse.Proofs.Check22
public import Bilayer.LevelFive.Reverse.Proofs.Check23
public import Bilayer.LevelFive.Reverse.Proofs.Check24
public import Bilayer.LevelFive.Reverse.Proofs.Check25
public import Bilayer.LevelFive.Reverse.Proofs.Check26
public import Bilayer.LevelFive.Reverse.Proofs.Check27
public import Bilayer.LevelFive.Reverse.Proofs.Check28
public import Bilayer.LevelFive.Reverse.Proofs.Check29
public import Bilayer.LevelFive.Reverse.Proofs.Check30
public import Bilayer.LevelFive.Reverse.Proofs.Check31
public import Bilayer.LevelFive.Reverse.Proofs.AllData

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Stamp.LevelFive.Reverse.Proofs
open Diagram Diagram.Compact Diagram.Weighted Packets.Folio
open Long (lo hi)

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem charged : batches.map (Packets.Folio.charge (reduced measure) 5 hi lo) = prices :=
  (Packets.Folio.append (Packets.Folio.append (Packets.Folio.append (Packets.Folio.append (Packets.Folio.append checked00 checked01) (Packets.Folio.append checked02 checked03)) (Packets.Folio.append (Packets.Folio.append checked04 checked05) (Packets.Folio.append checked06 checked07))) (Packets.Folio.append (Packets.Folio.append (Packets.Folio.append checked08 checked09) (Packets.Folio.append checked10 checked11)) (Packets.Folio.append (Packets.Folio.append checked12 checked13) (Packets.Folio.append checked14 checked15)))) (Packets.Folio.append (Packets.Folio.append (Packets.Folio.append (Packets.Folio.append checked16 checked17) (Packets.Folio.append checked18 checked19)) (Packets.Folio.append (Packets.Folio.append checked20 checked21) (Packets.Folio.append checked22 checked23))) (Packets.Folio.append (Packets.Folio.append (Packets.Folio.append checked24 checked25) (Packets.Folio.append checked26 checked27)) (Packets.Folio.append (Packets.Folio.append checked28 checked29) (Packets.Folio.append checked30 checked31)))))

end Bilayer.Triplet.Cluster.Stamp.LevelFive.Reverse.Proofs
