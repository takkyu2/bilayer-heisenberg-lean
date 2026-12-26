module

public import Bilayer.Iris.End.Residual
public import Bilayer.Duplex.Receipt
public import Bilayer.Iris.Station.Full
public import Bilayer.Iris.Right.Full
public import Bilayer.Iris.Trace.Basis0
public import Bilayer.Iris.Trace.Basis1
public import Bilayer.Iris.Trace.Basis2
public import Bilayer.Iris.Trace.Basis3
public import Bilayer.Iris.Trace.Basis4
public import Bilayer.Iris.Trace.Basis5
public import Bilayer.Iris.Mix.Full

/- Generated with scripts.iris_balance and scripts.iris_receipt. -/
@[expose] public section
noncomputable section
namespace XY.Square.Layers.Both.Atlas.End
open Dots (Verified scanned Index)
open Dots.Atlas (rates Pages spread sumNat)

set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 60000
set_option linter.style.longLine false

def signed : Pages :=
  endPage (spread Sheet.Trace.basis0)
    (spread Sheet.Trace.basis1)
    (spread Sheet.Trace.basis2)
    (spread Sheet.Trace.basis3)
    (spread Sheet.Trace.basis4)
    (spread Sheet.Trace.basis5)
    Station.right (liftPlane Layers.Atlas.Iris.Right.revenue) Mix.revenue residual

end XY.Square.Layers.Both.Atlas.End
