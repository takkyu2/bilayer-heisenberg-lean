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

theorem all_feesLine480 : Verified (rates (unmarked Mix.codes) residual fees) 480 4 := scanned (by decide +kernel)

theorem all_feesLine484 : Verified (rates (unmarked Mix.codes) residual fees) 484 4 := scanned (by decide +kernel)

theorem all_feesLine488 : Verified (rates (unmarked Mix.codes) residual fees) 488 4 := scanned (by decide +kernel)

theorem all_feesLine492 : Verified (rates (unmarked Mix.codes) residual fees) 492 4 := scanned (by decide +kernel)

theorem all_feesBlock480 : Verified (rates (unmarked Mix.codes) residual fees) 480 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 480 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 480 4 4
  all_feesLine480
  all_feesLine484)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 488 4 4
  all_feesLine488
  all_feesLine492))

end XY.Square.Layers.Both.Atlas.Start
