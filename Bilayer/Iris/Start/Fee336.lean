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

theorem all_feesLine336 : Verified (rates (unmarked Mix.codes) residual fees) 336 4 := scanned (by decide +kernel)

theorem all_feesLine340 : Verified (rates (unmarked Mix.codes) residual fees) 340 4 := scanned (by decide +kernel)

theorem all_feesLine344 : Verified (rates (unmarked Mix.codes) residual fees) 344 4 := scanned (by decide +kernel)

theorem all_feesLine348 : Verified (rates (unmarked Mix.codes) residual fees) 348 4 := scanned (by decide +kernel)

theorem all_feesBlock336 : Verified (rates (unmarked Mix.codes) residual fees) 336 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 336 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 336 4 4
  all_feesLine336
  all_feesLine340)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 344 4 4
  all_feesLine344
  all_feesLine348))

end XY.Square.Layers.Both.Atlas.Start
