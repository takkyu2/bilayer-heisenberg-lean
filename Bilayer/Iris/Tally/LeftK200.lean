module

public import Bilayer.Iris.Tally.LeftK200Part0
public import Bilayer.Iris.Tally.LeftK200Part1
public import Bilayer.Iris.Tally.LeftK200Part2
public import Bilayer.Iris.Tally.LeftK200Part3
public import Bilayer.Iris.Tally.LeftK200Part4
public import Bilayer.Iris.Tally.LeftK200Part5
public import Bilayer.Iris.Tally.LeftK200Part6
public import Bilayer.Iris.Tally.LeftK200Part7
public import Bilayer.Iris.Tally.LeftK200Part8
public import Bilayer.Iris.Tally.LeftK200Part9
public import Bilayer.Iris.Tally.LeftK200Part10
public import Bilayer.Iris.Tally.LeftK200Part11
public import Bilayer.Iris.Tally.LeftK200Part12
public import Bilayer.Iris.Tally.LeftK200Part13
public import Bilayer.Iris.Tally.LeftK200Part14
public import Bilayer.Iris.Tally.LeftK200Part15
public import Bilayer.Iris.Tally.LeftK200Part16
public import Bilayer.Iris.Tally.LeftK200Part17
public import Bilayer.Iris.Tally.LeftK200Part18
public import Bilayer.Iris.Tally.LeftK200Part19
public import Bilayer.Iris.Tally.LeftK200Part20
public import Bilayer.Iris.Tally.LeftK200Part21
public import Bilayer.Iris.Tally.LeftK200Part22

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

def atLeftK200 : Dots.Atlas.Singlet.Paid (liftPlane Layers.Atlas.Iris.Left.revenue) 200 :=
  shifted (Dots.Atlas.Singlet.merge (Dots.Atlas.Singlet.merge (Dots.Atlas.Singlet.stitch (Dots.Atlas.Singlet.stitch pLeftK200Part0 pLeftK200Part1 pLeftK200Part2) (Dots.Atlas.Singlet.merge pLeftK200Part3 pLeftK200Part4) pLeftK200Part5) (Dots.Atlas.Singlet.stitch (Dots.Atlas.Singlet.stitch (Dots.Atlas.Singlet.stitch pLeftK200Part6 pLeftK200Part7 pLeftK200Part8) (Dots.Atlas.Singlet.merge (Dots.Atlas.Singlet.merge pLeftK200Part9 pLeftK200Part10) pLeftK200Part11) pLeftK200Part12) (Dots.Atlas.Singlet.merge (Dots.Atlas.Singlet.merge (Dots.Atlas.Singlet.merge pLeftK200Part13 pLeftK200Part14) (Dots.Atlas.Singlet.merge pLeftK200Part15 pLeftK200Part16)) (Dots.Atlas.Singlet.merge (Dots.Atlas.Singlet.merge pLeftK200Part17 pLeftK200Part18) pLeftK200Part19)) pLeftK200Part20)) (Dots.Atlas.Singlet.merge pLeftK200Part21 pLeftK200Part22))

end XY.Square.Layers.Both.Atlas.Tally
