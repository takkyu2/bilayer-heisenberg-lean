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

theorem all_feesLine464 : Verified (rates (unmarked Mix.codes) residual fees) 464 4 := scanned (by decide +kernel)

theorem all_feesLine468 : Verified (rates (unmarked Mix.codes) residual fees) 468 4 := scanned (by decide +kernel)

theorem all_feesLine472 : Verified (rates (unmarked Mix.codes) residual fees) 472 4 := scanned (by decide +kernel)

theorem all_feesLine476 : Verified (rates (unmarked Mix.codes) residual fees) 476 4 := scanned (by decide +kernel)

theorem all_feesBlock464 : Verified (rates (unmarked Mix.codes) residual fees) 464 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 464 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 464 4 4
  all_feesLine464
  all_feesLine468)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 472 4 4
  all_feesLine472
  all_feesLine476))

end XY.Square.Layers.Both.Atlas.Start
