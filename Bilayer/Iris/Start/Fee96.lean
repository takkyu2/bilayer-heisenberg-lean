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

theorem all_feesLine96 : Verified (rates (unmarked Mix.codes) residual fees) 96 4 := scanned (by decide +kernel)

theorem all_feesLine100 : Verified (rates (unmarked Mix.codes) residual fees) 100 4 := scanned (by decide +kernel)

theorem all_feesLine104 : Verified (rates (unmarked Mix.codes) residual fees) 104 4 := scanned (by decide +kernel)

theorem all_feesLine108 : Verified (rates (unmarked Mix.codes) residual fees) 108 4 := scanned (by decide +kernel)

theorem all_feesBlock96 : Verified (rates (unmarked Mix.codes) residual fees) 96 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 96 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 96 4 4
  all_feesLine96
  all_feesLine100)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 104 4 4
  all_feesLine104
  all_feesLine108))

end XY.Square.Layers.Both.Atlas.Start
