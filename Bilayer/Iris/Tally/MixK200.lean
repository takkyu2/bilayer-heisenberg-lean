module

public import Bilayer.Iris.Tally.MixK200Part0
public import Bilayer.Iris.Tally.MixK200Part1
public import Bilayer.Iris.Tally.MixK200Part2
public import Bilayer.Iris.Tally.MixK200Part3
public import Bilayer.Iris.Tally.MixK200Part4
public import Bilayer.Iris.Tally.MixK200Part5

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

def atMixK200 : Dots.Atlas.Singlet.Paid Mix.revenue 200 :=
  (Dots.Atlas.Singlet.merge (Dots.Atlas.Singlet.merge pMixK200Part0 (Dots.Atlas.Singlet.stitch pMixK200Part1 pMixK200Part2 pMixK200Part3)) (Dots.Atlas.Singlet.merge pMixK200Part4 pMixK200Part5))

end XY.Square.Layers.Both.Atlas.Tally
