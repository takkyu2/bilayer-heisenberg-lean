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

theorem all_feesLine368 : Verified (rates (unmarked Mix.codes) residual fees) 368 4 := scanned (by decide +kernel)

theorem all_feesLine372 : Verified (rates (unmarked Mix.codes) residual fees) 372 4 := scanned (by decide +kernel)

theorem all_feesLine376 : Verified (rates (unmarked Mix.codes) residual fees) 376 4 := scanned (by decide +kernel)

theorem all_feesLine380 : Verified (rates (unmarked Mix.codes) residual fees) 380 4 := scanned (by decide +kernel)

theorem all_feesBlock368 : Verified (rates (unmarked Mix.codes) residual fees) 368 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 368 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 368 4 4
  all_feesLine368
  all_feesLine372)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 376 4 4
  all_feesLine376
  all_feesLine380))

end XY.Square.Layers.Both.Atlas.Start
