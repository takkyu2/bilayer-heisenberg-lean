module

public import Bilayer.Iris.Tally.LeftK201Part0
public import Bilayer.Iris.Tally.LeftK201Part1
public import Bilayer.Iris.Tally.LeftK201Part2
public import Bilayer.Iris.Tally.LeftK201Part3
public import Bilayer.Iris.Tally.LeftK201Part4
public import Bilayer.Iris.Tally.LeftK201Part5
public import Bilayer.Iris.Tally.LeftK201Part6
public import Bilayer.Iris.Tally.LeftK201Part7
public import Bilayer.Iris.Tally.LeftK201Part8
public import Bilayer.Iris.Tally.LeftK201Part9
public import Bilayer.Iris.Tally.LeftK201Part10
public import Bilayer.Iris.Tally.LeftK201Part11
public import Bilayer.Iris.Tally.LeftK201Part12
public import Bilayer.Iris.Tally.LeftK201Part13
public import Bilayer.Iris.Tally.LeftK201Part14
public import Bilayer.Iris.Tally.LeftK201Part15
public import Bilayer.Iris.Tally.LeftK201Part16
public import Bilayer.Iris.Tally.LeftK201Part17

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

def atLeftK201 : Dots.Atlas.Singlet.Paid (liftPlane Layers.Atlas.Iris.Left.revenue) 201 :=
  shifted (Dots.Atlas.Singlet.merge (Dots.Atlas.Singlet.merge (Dots.Atlas.Singlet.stitch (Dots.Atlas.Singlet.stitch pLeftK201Part0 pLeftK201Part1 pLeftK201Part2) pLeftK201Part3 pLeftK201Part4) (Dots.Atlas.Singlet.stitch (Dots.Atlas.Singlet.stitch pLeftK201Part5 (Dots.Atlas.Singlet.merge pLeftK201Part6 pLeftK201Part7) pLeftK201Part8) (Dots.Atlas.Singlet.merge (Dots.Atlas.Singlet.merge (Dots.Atlas.Singlet.merge pLeftK201Part9 pLeftK201Part10) (Dots.Atlas.Singlet.merge pLeftK201Part11 pLeftK201Part12)) (Dots.Atlas.Singlet.merge pLeftK201Part13 pLeftK201Part14)) pLeftK201Part15)) (Dots.Atlas.Singlet.merge pLeftK201Part16 pLeftK201Part17))

end XY.Square.Layers.Both.Atlas.Tally
