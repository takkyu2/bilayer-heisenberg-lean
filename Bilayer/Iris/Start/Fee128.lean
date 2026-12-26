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

theorem all_feesLine128 : Verified (rates (unmarked Mix.codes) residual fees) 128 4 := scanned (by decide +kernel)

theorem all_feesLine132 : Verified (rates (unmarked Mix.codes) residual fees) 132 4 := scanned (by decide +kernel)

theorem all_feesLine136 : Verified (rates (unmarked Mix.codes) residual fees) 136 4 := scanned (by decide +kernel)

theorem all_feesLine140 : Verified (rates (unmarked Mix.codes) residual fees) 140 4 := scanned (by decide +kernel)

theorem all_feesBlock128 : Verified (rates (unmarked Mix.codes) residual fees) 128 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 128 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 128 4 4
  all_feesLine128
  all_feesLine132)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 136 4 4
  all_feesLine136
  all_feesLine140))

end XY.Square.Layers.Both.Atlas.Start
