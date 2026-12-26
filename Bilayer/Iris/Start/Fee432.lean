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

theorem all_feesLine432 : Verified (rates (unmarked Mix.codes) residual fees) 432 4 := scanned (by decide +kernel)

theorem all_feesLine436 : Verified (rates (unmarked Mix.codes) residual fees) 436 4 := scanned (by decide +kernel)

theorem all_feesLine440 : Verified (rates (unmarked Mix.codes) residual fees) 440 4 := scanned (by decide +kernel)

theorem all_feesLine444 : Verified (rates (unmarked Mix.codes) residual fees) 444 4 := scanned (by decide +kernel)

theorem all_feesBlock432 : Verified (rates (unmarked Mix.codes) residual fees) 432 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 432 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 432 4 4
  all_feesLine432
  all_feesLine436)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 440 4 4
  all_feesLine440
  all_feesLine444))

end XY.Square.Layers.Both.Atlas.Start
