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

theorem all_feesLine80 : Verified (rates (unmarked Mix.codes) residual fees) 80 4 := scanned (by decide +kernel)

theorem all_feesLine84 : Verified (rates (unmarked Mix.codes) residual fees) 84 4 := scanned (by decide +kernel)

theorem all_feesLine88 : Verified (rates (unmarked Mix.codes) residual fees) 88 4 := scanned (by decide +kernel)

theorem all_feesLine92 : Verified (rates (unmarked Mix.codes) residual fees) 92 4 := scanned (by decide +kernel)

theorem all_feesBlock80 : Verified (rates (unmarked Mix.codes) residual fees) 80 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 80 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 80 4 4
  all_feesLine80
  all_feesLine84)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 88 4 4
  all_feesLine88
  all_feesLine92))

end XY.Square.Layers.Both.Atlas.Start
