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

theorem all_feesLine208 : Verified (rates (unmarked Mix.codes) residual fees) 208 4 := scanned (by decide +kernel)

theorem all_feesLine212 : Verified (rates (unmarked Mix.codes) residual fees) 212 4 := scanned (by decide +kernel)

theorem all_feesLine216 : Verified (rates (unmarked Mix.codes) residual fees) 216 4 := scanned (by decide +kernel)

theorem all_feesLine220 : Verified (rates (unmarked Mix.codes) residual fees) 220 4 := scanned (by decide +kernel)

theorem all_feesBlock208 : Verified (rates (unmarked Mix.codes) residual fees) 208 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 208 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 208 4 4
  all_feesLine208
  all_feesLine212)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 216 4 4
  all_feesLine216
  all_feesLine220))

end XY.Square.Layers.Both.Atlas.Start
