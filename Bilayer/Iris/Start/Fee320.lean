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

theorem all_feesLine320 : Verified (rates (unmarked Mix.codes) residual fees) 320 4 := scanned (by decide +kernel)

theorem all_feesLine324 : Verified (rates (unmarked Mix.codes) residual fees) 324 4 := scanned (by decide +kernel)

theorem all_feesLine328 : Verified (rates (unmarked Mix.codes) residual fees) 328 4 := scanned (by decide +kernel)

theorem all_feesLine332 : Verified (rates (unmarked Mix.codes) residual fees) 332 4 := scanned (by decide +kernel)

theorem all_feesBlock320 : Verified (rates (unmarked Mix.codes) residual fees) 320 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 320 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 320 4 4
  all_feesLine320
  all_feesLine324)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 328 4 4
  all_feesLine328
  all_feesLine332))

end XY.Square.Layers.Both.Atlas.Start
