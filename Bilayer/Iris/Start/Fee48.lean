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

theorem all_feesLine48 : Verified (rates (unmarked Mix.codes) residual fees) 48 4 := scanned (by decide +kernel)

theorem all_feesLine52 : Verified (rates (unmarked Mix.codes) residual fees) 52 4 := scanned (by decide +kernel)

theorem all_feesLine56 : Verified (rates (unmarked Mix.codes) residual fees) 56 4 := scanned (by decide +kernel)

theorem all_feesLine60 : Verified (rates (unmarked Mix.codes) residual fees) 60 4 := scanned (by decide +kernel)

theorem all_feesBlock48 : Verified (rates (unmarked Mix.codes) residual fees) 48 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 48 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 48 4 4
  all_feesLine48
  all_feesLine52)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 56 4 4
  all_feesLine56
  all_feesLine60))

end XY.Square.Layers.Both.Atlas.Start
