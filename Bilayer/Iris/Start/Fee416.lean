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

theorem all_feesLine416 : Verified (rates (unmarked Mix.codes) residual fees) 416 4 := scanned (by decide +kernel)

theorem all_feesLine420 : Verified (rates (unmarked Mix.codes) residual fees) 420 4 := scanned (by decide +kernel)

theorem all_feesLine424 : Verified (rates (unmarked Mix.codes) residual fees) 424 4 := scanned (by decide +kernel)

theorem all_feesLine428 : Verified (rates (unmarked Mix.codes) residual fees) 428 4 := scanned (by decide +kernel)

theorem all_feesBlock416 : Verified (rates (unmarked Mix.codes) residual fees) 416 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 416 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 416 4 4
  all_feesLine416
  all_feesLine420)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 424 4 4
  all_feesLine424
  all_feesLine428))

end XY.Square.Layers.Both.Atlas.Start
