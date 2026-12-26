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

theorem all_feesLine272 : Verified (rates (unmarked Mix.codes) residual fees) 272 4 := scanned (by decide +kernel)

theorem all_feesLine276 : Verified (rates (unmarked Mix.codes) residual fees) 276 4 := scanned (by decide +kernel)

theorem all_feesLine280 : Verified (rates (unmarked Mix.codes) residual fees) 280 4 := scanned (by decide +kernel)

theorem all_feesLine284 : Verified (rates (unmarked Mix.codes) residual fees) 284 4 := scanned (by decide +kernel)

theorem all_feesBlock272 : Verified (rates (unmarked Mix.codes) residual fees) 272 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 272 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 272 4 4
  all_feesLine272
  all_feesLine276)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 280 4 4
  all_feesLine280
  all_feesLine284))

end XY.Square.Layers.Both.Atlas.Start
