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

theorem all_feesLine288 : Verified (rates (unmarked Mix.codes) residual fees) 288 4 := scanned (by decide +kernel)

theorem all_feesLine292 : Verified (rates (unmarked Mix.codes) residual fees) 292 4 := scanned (by decide +kernel)

theorem all_feesLine296 : Verified (rates (unmarked Mix.codes) residual fees) 296 4 := scanned (by decide +kernel)

theorem all_feesLine300 : Verified (rates (unmarked Mix.codes) residual fees) 300 4 := scanned (by decide +kernel)

theorem all_feesBlock288 : Verified (rates (unmarked Mix.codes) residual fees) 288 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 288 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 288 4 4
  all_feesLine288
  all_feesLine292)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 296 4 4
  all_feesLine296
  all_feesLine300))

end XY.Square.Layers.Both.Atlas.Start
