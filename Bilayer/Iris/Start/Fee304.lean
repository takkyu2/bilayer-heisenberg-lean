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

theorem all_feesLine304 : Verified (rates (unmarked Mix.codes) residual fees) 304 4 := scanned (by decide +kernel)

theorem all_feesLine308 : Verified (rates (unmarked Mix.codes) residual fees) 308 4 := scanned (by decide +kernel)

theorem all_feesLine312 : Verified (rates (unmarked Mix.codes) residual fees) 312 4 := scanned (by decide +kernel)

theorem all_feesLine316 : Verified (rates (unmarked Mix.codes) residual fees) 316 4 := scanned (by decide +kernel)

theorem all_feesBlock304 : Verified (rates (unmarked Mix.codes) residual fees) 304 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 304 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 304 4 4
  all_feesLine304
  all_feesLine308)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 312 4 4
  all_feesLine312
  all_feesLine316))

end XY.Square.Layers.Both.Atlas.Start
