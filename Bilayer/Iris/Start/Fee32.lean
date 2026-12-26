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

theorem all_feesLine32 : Verified (rates (unmarked Mix.codes) residual fees) 32 4 := scanned (by decide +kernel)

theorem all_feesLine36 : Verified (rates (unmarked Mix.codes) residual fees) 36 4 := scanned (by decide +kernel)

theorem all_feesLine40 : Verified (rates (unmarked Mix.codes) residual fees) 40 4 := scanned (by decide +kernel)

theorem all_feesLine44 : Verified (rates (unmarked Mix.codes) residual fees) 44 4 := scanned (by decide +kernel)

theorem all_feesBlock32 : Verified (rates (unmarked Mix.codes) residual fees) 32 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 32 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 32 4 4
  all_feesLine32
  all_feesLine36)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 40 4 4
  all_feesLine40
  all_feesLine44))

end XY.Square.Layers.Both.Atlas.Start
