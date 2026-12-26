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

theorem all_feesLine112 : Verified (rates (unmarked Mix.codes) residual fees) 112 4 := scanned (by decide +kernel)

theorem all_feesLine116 : Verified (rates (unmarked Mix.codes) residual fees) 116 4 := scanned (by decide +kernel)

theorem all_feesLine120 : Verified (rates (unmarked Mix.codes) residual fees) 120 4 := scanned (by decide +kernel)

theorem all_feesLine124 : Verified (rates (unmarked Mix.codes) residual fees) 124 4 := scanned (by decide +kernel)

theorem all_feesBlock112 : Verified (rates (unmarked Mix.codes) residual fees) 112 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 112 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 112 4 4
  all_feesLine112
  all_feesLine116)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 120 4 4
  all_feesLine120
  all_feesLine124))

end XY.Square.Layers.Both.Atlas.Start
