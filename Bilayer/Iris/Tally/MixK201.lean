module

public import Bilayer.Iris.Tally.MixK201Part0
public import Bilayer.Iris.Tally.MixK201Part1
public import Bilayer.Iris.Tally.MixK201Part2
public import Bilayer.Iris.Tally.MixK201Part3

/- Generated with scripts.iris_balance and scripts.iris_receipt. -/
@[expose] public section
noncomputable section
namespace XY.Square.Layers.Both.Atlas.Tally
open Dots (Verified scanned Index)
open Dots.Atlas (rates Pages spread sumNat)

set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 60000
set_option linter.style.longLine false

def atMixK201 : Dots.Atlas.Singlet.Paid Mix.revenue 201 :=
  (Dots.Atlas.Singlet.merge (Dots.Atlas.Singlet.merge pMixK201Part0 pMixK201Part1) (Dots.Atlas.Singlet.merge pMixK201Part2 pMixK201Part3))

end XY.Square.Layers.Both.Atlas.Tally
