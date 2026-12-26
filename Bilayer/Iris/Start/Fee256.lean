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

theorem all_feesLine256 : Verified (rates (unmarked Mix.codes) residual fees) 256 4 := scanned (by decide +kernel)

theorem all_feesLine260 : Verified (rates (unmarked Mix.codes) residual fees) 260 4 := scanned (by decide +kernel)

theorem all_feesLine264 : Verified (rates (unmarked Mix.codes) residual fees) 264 4 := scanned (by decide +kernel)

theorem all_feesLine268 : Verified (rates (unmarked Mix.codes) residual fees) 268 4 := scanned (by decide +kernel)

theorem all_feesBlock256 : Verified (rates (unmarked Mix.codes) residual fees) 256 16 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 256 8 8
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 256 4 4
  all_feesLine256
  all_feesLine260)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 264 4 4
  all_feesLine264
  all_feesLine268))

end XY.Square.Layers.Both.Atlas.Start
