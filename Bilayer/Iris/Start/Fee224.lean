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

theorem all_feesLine224 : Verified (rates (unmarked Mix.codes) residual fees) 224 4 := scanned (by decide +kernel)

theorem all_feesLine228 : Verified (rates (unmarked Mix.codes) residual fees) 228 4 := scanned (by decide +kernel)

theorem all_feesLine232 : Verified (rates (unmarked Mix.codes) residual fees) 232 4 := scanned (by decide +kernel)

theorem all_feesLine236 : Verified (rates (unmarked Mix.codes) residual fees) 236 4 := scanned (by decide +kernel)

theorem all_feesBlock224 : Verified (rates (unmarked Mix.codes) residual fees) 224 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 224 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 224 4 4
  all_feesLine224
  all_feesLine228)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 232 4 4
  all_feesLine232
  all_feesLine236))

end XY.Square.Layers.Both.Atlas.Start
