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

theorem all_feesLine160 : Verified (rates (unmarked Mix.codes) residual fees) 160 4 := scanned (by decide +kernel)

theorem all_feesLine164 : Verified (rates (unmarked Mix.codes) residual fees) 164 4 := scanned (by decide +kernel)

theorem all_feesLine168 : Verified (rates (unmarked Mix.codes) residual fees) 168 4 := scanned (by decide +kernel)

theorem all_feesLine172 : Verified (rates (unmarked Mix.codes) residual fees) 172 4 := scanned (by decide +kernel)

theorem all_feesBlock160 : Verified (rates (unmarked Mix.codes) residual fees) 160 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 160 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 160 4 4
  all_feesLine160
  all_feesLine164)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 168 4 4
  all_feesLine168
  all_feesLine172))

end XY.Square.Layers.Both.Atlas.Start
