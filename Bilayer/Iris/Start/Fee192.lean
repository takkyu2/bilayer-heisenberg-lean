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

theorem all_feesLine192 : Verified (rates (unmarked Mix.codes) residual fees) 192 4 := scanned (by decide +kernel)

theorem all_feesLine196 : Verified (rates (unmarked Mix.codes) residual fees) 196 4 := scanned (by decide +kernel)

theorem all_feesLine200 : Verified (rates (unmarked Mix.codes) residual fees) 200 4 := scanned (by decide +kernel)

theorem all_feesLine204 : Verified (rates (unmarked Mix.codes) residual fees) 204 4 := scanned (by decide +kernel)

theorem all_feesBlock192 : Verified (rates (unmarked Mix.codes) residual fees) 192 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 192 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 192 4 4
  all_feesLine192
  all_feesLine196)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 200 4 4
  all_feesLine200
  all_feesLine204))

end XY.Square.Layers.Both.Atlas.Start
