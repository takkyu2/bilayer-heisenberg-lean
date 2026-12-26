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

theorem all_feesLine144 : Verified (rates (unmarked Mix.codes) residual fees) 144 4 := scanned (by decide +kernel)

theorem all_feesLine148 : Verified (rates (unmarked Mix.codes) residual fees) 148 4 := scanned (by decide +kernel)

theorem all_feesLine152 : Verified (rates (unmarked Mix.codes) residual fees) 152 4 := scanned (by decide +kernel)

theorem all_feesLine156 : Verified (rates (unmarked Mix.codes) residual fees) 156 4 := scanned (by decide +kernel)

theorem all_feesBlock144 : Verified (rates (unmarked Mix.codes) residual fees) 144 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 144 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 144 4 4
  all_feesLine144
  all_feesLine148)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 152 4 4
  all_feesLine152
  all_feesLine156))

end XY.Square.Layers.Both.Atlas.Start
