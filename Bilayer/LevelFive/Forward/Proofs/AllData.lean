module

public import Bilayer.LevelFive.Forward.Proofs.Data00
public import Bilayer.LevelFive.Forward.Proofs.Data01
public import Bilayer.LevelFive.Forward.Proofs.Data02
public import Bilayer.LevelFive.Forward.Proofs.Data03
public import Bilayer.LevelFive.Forward.Proofs.Data04
public import Bilayer.LevelFive.Forward.Proofs.Data05
public import Bilayer.LevelFive.Forward.Proofs.Data06
public import Bilayer.LevelFive.Forward.Proofs.Data07
public import Bilayer.LevelFive.Forward.Proofs.Data08
public import Bilayer.LevelFive.Forward.Proofs.Data09
public import Bilayer.LevelFive.Forward.Proofs.Data10
public import Bilayer.LevelFive.Forward.Proofs.Data11
public import Bilayer.LevelFive.Forward.Proofs.Data12
public import Bilayer.LevelFive.Forward.Proofs.Data13
public import Bilayer.LevelFive.Forward.Proofs.Data14
public import Bilayer.LevelFive.Forward.Proofs.Data15
public import Bilayer.LevelFive.Forward.Proofs.Data16
public import Bilayer.LevelFive.Forward.Proofs.Data17
public import Bilayer.LevelFive.Forward.Proofs.Data18
public import Bilayer.LevelFive.Forward.Proofs.Data19
public import Bilayer.LevelFive.Forward.Proofs.Data20
public import Bilayer.LevelFive.Forward.Proofs.Data21
public import Bilayer.LevelFive.Forward.Proofs.Data22
public import Bilayer.LevelFive.Forward.Proofs.Data23
public import Bilayer.LevelFive.Forward.Proofs.Data24
public import Bilayer.LevelFive.Forward.Proofs.Data25
public import Bilayer.LevelFive.Forward.Proofs.Data26
public import Bilayer.LevelFive.Forward.Proofs.Data27
public import Bilayer.LevelFive.Forward.Proofs.Data28
public import Bilayer.LevelFive.Forward.Proofs.Data29
public import Bilayer.LevelFive.Forward.Proofs.Data30
public import Bilayer.LevelFive.Forward.Proofs.Data31

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Stamp.LevelFive.Forward.Proofs
open Diagram Diagram.Compact Diagram.Weighted Packets.Folio
open Long (lo hi)

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def batches : List Rows :=
  (((((group00 ++ group01) ++ (group02 ++ group03)) ++ ((group04 ++ group05) ++ (group06 ++ group07))) ++ (((group08 ++ group09) ++ (group10 ++ group11)) ++ ((group12 ++ group13) ++ (group14 ++ group15)))) ++ ((((group16 ++ group17) ++ (group18 ++ group19)) ++ ((group20 ++ group21) ++ (group22 ++ group23))) ++ (((group24 ++ group25) ++ (group26 ++ group27)) ++ ((group28 ++ group29) ++ (group30 ++ group31)))))

def prices : List Bill :=
  (((((bill00 ++ bill01) ++ (bill02 ++ bill03)) ++ ((bill04 ++ bill05) ++ (bill06 ++ bill07))) ++ (((bill08 ++ bill09) ++ (bill10 ++ bill11)) ++ ((bill12 ++ bill13) ++ (bill14 ++ bill15)))) ++ ((((bill16 ++ bill17) ++ (bill18 ++ bill19)) ++ ((bill20 ++ bill21) ++ (bill22 ++ bill23))) ++ (((bill24 ++ bill25) ++ (bill26 ++ bill27)) ++ ((bill28 ++ bill29) ++ (bill30 ++ bill31)))))

end Bilayer.Triplet.Cluster.Stamp.LevelFive.Forward.Proofs
