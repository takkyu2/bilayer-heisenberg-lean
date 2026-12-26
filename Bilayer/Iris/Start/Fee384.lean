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

theorem all_feesLine384 : Verified (rates (unmarked Mix.codes) residual fees) 384 4 := scanned (by decide +kernel)

theorem all_feesLine388 : Verified (rates (unmarked Mix.codes) residual fees) 388 4 := scanned (by decide +kernel)

theorem all_feesLine392 : Verified (rates (unmarked Mix.codes) residual fees) 392 4 := scanned (by decide +kernel)

theorem all_feesLine396 : Verified (rates (unmarked Mix.codes) residual fees) 396 4 := scanned (by decide +kernel)

theorem all_feesBlock384 : Verified (rates (unmarked Mix.codes) residual fees) 384 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 384 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 384 4 4
  all_feesLine384
  all_feesLine388)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 392 4 4
  all_feesLine392
  all_feesLine396))

end XY.Square.Layers.Both.Atlas.Start
