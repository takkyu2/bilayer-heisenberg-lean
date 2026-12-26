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

theorem all_feesLine240 : Verified (rates (unmarked Mix.codes) residual fees) 240 4 := scanned (by decide +kernel)

theorem all_feesLine244 : Verified (rates (unmarked Mix.codes) residual fees) 244 4 := scanned (by decide +kernel)

theorem all_feesLine248 : Verified (rates (unmarked Mix.codes) residual fees) 248 4 := scanned (by decide +kernel)

theorem all_feesLine252 : Verified (rates (unmarked Mix.codes) residual fees) 252 4 := scanned (by decide +kernel)

theorem all_feesBlock240 : Verified (rates (unmarked Mix.codes) residual fees) 240 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 240 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 240 4 4
  all_feesLine240
  all_feesLine244)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 248 4 4
  all_feesLine248
  all_feesLine252))

end XY.Square.Layers.Both.Atlas.Start
