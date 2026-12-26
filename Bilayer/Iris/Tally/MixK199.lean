module

public import Bilayer.Iris.Tally.MixK199Part0
public import Bilayer.Iris.Tally.MixK199Part1
public import Bilayer.Iris.Tally.MixK199Part2
public import Bilayer.Iris.Tally.MixK199Part3
public import Bilayer.Iris.Tally.MixK199Part4
public import Bilayer.Iris.Tally.MixK199Part5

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

def atMixK199 : Dots.Atlas.Singlet.Paid Mix.revenue 199 :=
  (Dots.Atlas.Singlet.merge (Dots.Atlas.Singlet.merge pMixK199Part0 (Dots.Atlas.Singlet.stitch pMixK199Part1 pMixK199Part2 pMixK199Part3)) (Dots.Atlas.Singlet.merge pMixK199Part4 pMixK199Part5))

end XY.Square.Layers.Both.Atlas.Tally
