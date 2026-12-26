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

theorem all_feesLine64 : Verified (rates (unmarked Mix.codes) residual fees) 64 4 := scanned (by decide +kernel)

theorem all_feesLine68 : Verified (rates (unmarked Mix.codes) residual fees) 68 4 := scanned (by decide +kernel)

theorem all_feesLine72 : Verified (rates (unmarked Mix.codes) residual fees) 72 4 := scanned (by decide +kernel)

theorem all_feesLine76 : Verified (rates (unmarked Mix.codes) residual fees) 76 4 := scanned (by decide +kernel)

theorem all_feesBlock64 : Verified (rates (unmarked Mix.codes) residual fees) 64 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 64 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 64 4 4
  all_feesLine64
  all_feesLine68)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 72 4 4
  all_feesLine72
  all_feesLine76))

end XY.Square.Layers.Both.Atlas.Start
