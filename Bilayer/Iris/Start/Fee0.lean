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

theorem all_feesLine0 : Verified (rates (unmarked Mix.codes) residual fees) 0 4 := scanned (by decide +kernel)

theorem all_feesLine4 : Verified (rates (unmarked Mix.codes) residual fees) 4 4 := scanned (by decide +kernel)

theorem all_feesLine8 : Verified (rates (unmarked Mix.codes) residual fees) 8 4 := scanned (by decide +kernel)

theorem all_feesLine12 : Verified (rates (unmarked Mix.codes) residual fees) 12 4 := scanned (by decide +kernel)

theorem all_feesBlock0 : Verified (rates (unmarked Mix.codes) residual fees) 0 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 0 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 0 4 4
  all_feesLine0
  all_feesLine4)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 8 4 4
  all_feesLine8
  all_feesLine12))

end XY.Square.Layers.Both.Atlas.Start
