module

public import Bilayer.Iris.Start.Residual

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

theorem all_feesLine16 : Verified (rates (unmarked Mix.codes) residual fees) 16 4 := scanned (by decide +kernel)

theorem all_feesLine20 : Verified (rates (unmarked Mix.codes) residual fees) 20 4 := scanned (by decide +kernel)

theorem all_feesLine24 : Verified (rates (unmarked Mix.codes) residual fees) 24 4 := scanned (by decide +kernel)

theorem all_feesLine28 : Verified (rates (unmarked Mix.codes) residual fees) 28 4 := scanned (by decide +kernel)

theorem all_feesBlock16 : Verified (rates (unmarked Mix.codes) residual fees) 16 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 16 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 16 4 4
  all_feesLine16
  all_feesLine20)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 24 4 4
  all_feesLine24
  all_feesLine28))

end XY.Square.Layers.Both.Atlas.Start
