module

public import Bilayer.Duplex.Cache
public import Bilayer.Iris.Mix.Full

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

def pMixK200Part4 : Dots.Atlas.Singlet.Paid Mix.WallR0to2Square 200 :=
  Dots.Atlas.Singlet.paid (0x0) 0 (by decide +kernel)

end XY.Square.Layers.Both.Atlas.Tally
