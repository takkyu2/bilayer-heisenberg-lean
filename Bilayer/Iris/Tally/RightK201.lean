module

public import Bilayer.Iris.Tally.RightK201Part0
public import Bilayer.Iris.Tally.RightK201Part1
public import Bilayer.Iris.Tally.RightK201Part2
public import Bilayer.Iris.Tally.RightK201Part3
public import Bilayer.Iris.Tally.RightK201Part4
public import Bilayer.Iris.Tally.RightK201Part5
public import Bilayer.Iris.Tally.RightK201Part6
public import Bilayer.Iris.Tally.RightK201Part7
public import Bilayer.Iris.Tally.RightK201Part8
public import Bilayer.Iris.Tally.RightK201Part9
public import Bilayer.Iris.Tally.RightK201Part10
public import Bilayer.Iris.Tally.RightK201Part11
public import Bilayer.Iris.Tally.RightK201Part12
public import Bilayer.Iris.Tally.RightK201Part13
public import Bilayer.Iris.Tally.RightK201Part14
public import Bilayer.Iris.Tally.RightK201Part15
public import Bilayer.Iris.Tally.RightK201Part16
public import Bilayer.Iris.Tally.RightK201Part17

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

def atRightK201 : Dots.Atlas.Singlet.Paid (liftPlane Layers.Atlas.Iris.Right.revenue) 201 :=
  shifted (Dots.Atlas.Singlet.merge (Dots.Atlas.Singlet.merge (Dots.Atlas.Singlet.stitch (Dots.Atlas.Singlet.stitch pRightK201Part0 pRightK201Part1 pRightK201Part2) pRightK201Part3 pRightK201Part4) (Dots.Atlas.Singlet.stitch (Dots.Atlas.Singlet.stitch pRightK201Part5 (Dots.Atlas.Singlet.merge pRightK201Part6 pRightK201Part7) pRightK201Part8) (Dots.Atlas.Singlet.merge (Dots.Atlas.Singlet.merge (Dots.Atlas.Singlet.merge pRightK201Part9 pRightK201Part10) (Dots.Atlas.Singlet.merge pRightK201Part11 pRightK201Part12)) (Dots.Atlas.Singlet.merge pRightK201Part13 pRightK201Part14)) pRightK201Part15)) (Dots.Atlas.Singlet.merge pRightK201Part16 pRightK201Part17))

end XY.Square.Layers.Both.Atlas.Tally
