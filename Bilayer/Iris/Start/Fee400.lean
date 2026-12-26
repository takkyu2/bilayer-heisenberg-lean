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

theorem all_feesLine400 : Verified (rates (unmarked Mix.codes) residual fees) 400 4 := scanned (by decide +kernel)

theorem all_feesLine404 : Verified (rates (unmarked Mix.codes) residual fees) 404 4 := scanned (by decide +kernel)

theorem all_feesLine408 : Verified (rates (unmarked Mix.codes) residual fees) 408 4 := scanned (by decide +kernel)

theorem all_feesLine412 : Verified (rates (unmarked Mix.codes) residual fees) 412 4 := scanned (by decide +kernel)

theorem all_feesBlock400 : Verified (rates (unmarked Mix.codes) residual fees) 400 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 400 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 400 4 4
  all_feesLine400
  all_feesLine404)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 408 4 4
  all_feesLine408
  all_feesLine412))

end XY.Square.Layers.Both.Atlas.Start
