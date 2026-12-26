module

public import Bilayer.Iris.Tally.RightK200Part0
public import Bilayer.Iris.Tally.RightK200Part1
public import Bilayer.Iris.Tally.RightK200Part2
public import Bilayer.Iris.Tally.RightK200Part3
public import Bilayer.Iris.Tally.RightK200Part4
public import Bilayer.Iris.Tally.RightK200Part5
public import Bilayer.Iris.Tally.RightK200Part6
public import Bilayer.Iris.Tally.RightK200Part7
public import Bilayer.Iris.Tally.RightK200Part8
public import Bilayer.Iris.Tally.RightK200Part9
public import Bilayer.Iris.Tally.RightK200Part10
public import Bilayer.Iris.Tally.RightK200Part11
public import Bilayer.Iris.Tally.RightK200Part12
public import Bilayer.Iris.Tally.RightK200Part13
public import Bilayer.Iris.Tally.RightK200Part14
public import Bilayer.Iris.Tally.RightK200Part15
public import Bilayer.Iris.Tally.RightK200Part16
public import Bilayer.Iris.Tally.RightK200Part17
public import Bilayer.Iris.Tally.RightK200Part18
public import Bilayer.Iris.Tally.RightK200Part19
public import Bilayer.Iris.Tally.RightK200Part20
public import Bilayer.Iris.Tally.RightK200Part21
public import Bilayer.Iris.Tally.RightK200Part22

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

def atRightK200 : Dots.Atlas.Singlet.Paid (liftPlane Layers.Atlas.Iris.Right.revenue) 200 :=
  shifted (Dots.Atlas.Singlet.merge (Dots.Atlas.Singlet.merge (Dots.Atlas.Singlet.stitch (Dots.Atlas.Singlet.stitch pRightK200Part0 pRightK200Part1 pRightK200Part2) (Dots.Atlas.Singlet.merge pRightK200Part3 pRightK200Part4) pRightK200Part5) (Dots.Atlas.Singlet.stitch (Dots.Atlas.Singlet.stitch (Dots.Atlas.Singlet.stitch pRightK200Part6 pRightK200Part7 pRightK200Part8) (Dots.Atlas.Singlet.merge (Dots.Atlas.Singlet.merge pRightK200Part9 pRightK200Part10) pRightK200Part11) pRightK200Part12) (Dots.Atlas.Singlet.merge (Dots.Atlas.Singlet.merge (Dots.Atlas.Singlet.merge pRightK200Part13 pRightK200Part14) (Dots.Atlas.Singlet.merge pRightK200Part15 pRightK200Part16)) (Dots.Atlas.Singlet.merge (Dots.Atlas.Singlet.merge pRightK200Part17 pRightK200Part18) pRightK200Part19)) pRightK200Part20)) (Dots.Atlas.Singlet.merge pRightK200Part21 pRightK200Part22))

end XY.Square.Layers.Both.Atlas.Tally
