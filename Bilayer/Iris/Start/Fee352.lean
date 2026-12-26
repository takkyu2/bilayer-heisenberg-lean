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

theorem all_feesLine352 : Verified (rates (unmarked Mix.codes) residual fees) 352 4 := scanned (by decide +kernel)

theorem all_feesLine356 : Verified (rates (unmarked Mix.codes) residual fees) 356 4 := scanned (by decide +kernel)

theorem all_feesLine360 : Verified (rates (unmarked Mix.codes) residual fees) 360 4 := scanned (by decide +kernel)

theorem all_feesLine364 : Verified (rates (unmarked Mix.codes) residual fees) 364 4 := scanned (by decide +kernel)

theorem all_feesBlock352 : Verified (rates (unmarked Mix.codes) residual fees) 352 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 352 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 352 4 4
  all_feesLine352
  all_feesLine356)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 360 4 4
  all_feesLine360
  all_feesLine364))

end XY.Square.Layers.Both.Atlas.Start
