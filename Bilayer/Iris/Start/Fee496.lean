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

theorem all_feesLine496 : Verified (rates (unmarked Mix.codes) residual fees) 496 4 := scanned (by decide +kernel)

theorem all_feesLine500 : Verified (rates (unmarked Mix.codes) residual fees) 500 4 := scanned (by decide +kernel)

theorem all_feesLine504 : Verified (rates (unmarked Mix.codes) residual fees) 504 4 := scanned (by decide +kernel)

theorem all_feesLine508 : Verified (rates (unmarked Mix.codes) residual fees) 508 4 := scanned (by decide +kernel)

theorem all_feesBlock496 : Verified (rates (unmarked Mix.codes) residual fees) 496 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 496 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 496 4 4
  all_feesLine496
  all_feesLine500)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 504 4 4
  all_feesLine504
  all_feesLine508))

end XY.Square.Layers.Both.Atlas.Start
