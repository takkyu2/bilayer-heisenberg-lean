module

public import Bilayer.Iris.Start.Residual
public import Bilayer.Duplex.Receipt
public import Bilayer.Iris.Station.Full
public import Bilayer.Iris.Left.Full
public import Bilayer.Iris.Trace.Basis0

/- Generated with scripts.iris_balance and scripts.iris_receipt. -/
@[expose] public section
noncomputable section
namespace XY.Square.Layers.Both.Atlas.Start
open Dots (Verified scanned Index)
open Dots.Atlas (rates Pages spread sumNat)

set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 60000
set_option linter.style.longLine false

def signed : Pages :=
  startPage (spread Sheet.Trace.basis0)
    Station.left (liftPlane Layers.Atlas.Iris.Left.revenue) residual

end XY.Square.Layers.Both.Atlas.Start
