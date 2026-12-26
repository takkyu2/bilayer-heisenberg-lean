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

theorem all_feesLine176 : Verified (rates (unmarked Mix.codes) residual fees) 176 4 := scanned (by decide +kernel)

theorem all_feesLine180 : Verified (rates (unmarked Mix.codes) residual fees) 180 4 := scanned (by decide +kernel)

theorem all_feesLine184 : Verified (rates (unmarked Mix.codes) residual fees) 184 4 := scanned (by decide +kernel)

theorem all_feesLine188 : Verified (rates (unmarked Mix.codes) residual fees) 188 4 := scanned (by decide +kernel)

theorem all_feesBlock176 : Verified (rates (unmarked Mix.codes) residual fees) 176 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 176 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 176 4 4
  all_feesLine176
  all_feesLine180)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 184 4 4
  all_feesLine184
  all_feesLine188))

end XY.Square.Layers.Both.Atlas.Start
