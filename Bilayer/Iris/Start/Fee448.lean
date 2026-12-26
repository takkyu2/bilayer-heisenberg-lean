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

theorem all_feesLine448 : Verified (rates (unmarked Mix.codes) residual fees) 448 4 := scanned (by decide +kernel)

theorem all_feesLine452 : Verified (rates (unmarked Mix.codes) residual fees) 452 4 := scanned (by decide +kernel)

theorem all_feesLine456 : Verified (rates (unmarked Mix.codes) residual fees) 456 4 := scanned (by decide +kernel)

theorem all_feesLine460 : Verified (rates (unmarked Mix.codes) residual fees) 460 4 := scanned (by decide +kernel)

theorem all_feesBlock448 : Verified (rates (unmarked Mix.codes) residual fees) 448 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 448 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 448 4 4
  all_feesLine448
  all_feesLine452)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 456 4 4
  all_feesLine456
  all_feesLine460))

end XY.Square.Layers.Both.Atlas.Start
