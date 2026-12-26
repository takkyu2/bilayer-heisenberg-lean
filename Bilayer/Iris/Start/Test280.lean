module

public import Bilayer.Iris.Start.Sum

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

theorem all_zeroLine280 : Verified (Dots.closed ∘ signed) 280 1 := scanned (by decide +kernel)

theorem all_zeroLine281 : Verified (Dots.closed ∘ signed) 281 1 := scanned (by decide +kernel)

theorem all_zeroLine282 : Verified (Dots.closed ∘ signed) 282 1 := scanned (by decide +kernel)

theorem all_zeroLine283 : Verified (Dots.closed ∘ signed) 283 1 := scanned (by decide +kernel)

theorem all_zeroLine284 : Verified (Dots.closed ∘ signed) 284 1 := scanned (by decide +kernel)

theorem all_zeroLine285 : Verified (Dots.closed ∘ signed) 285 1 := scanned (by decide +kernel)

theorem all_zeroLine286 : Verified (Dots.closed ∘ signed) 286 1 := scanned (by decide +kernel)

theorem all_zeroLine287 : Verified (Dots.closed ∘ signed) 287 1 := scanned (by decide +kernel)

theorem all_zeroBlock280 : Verified (Dots.closed ∘ signed) 280 8 :=
  (@Verified.join (Dots.closed ∘ signed) 280 4 4
  (@Verified.join (Dots.closed ∘ signed) 280 2 2
  (@Verified.join (Dots.closed ∘ signed) 280 1 1
  all_zeroLine280
  all_zeroLine281)
  (@Verified.join (Dots.closed ∘ signed) 282 1 1
  all_zeroLine282
  all_zeroLine283))
  (@Verified.join (Dots.closed ∘ signed) 284 2 2
  (@Verified.join (Dots.closed ∘ signed) 284 1 1
  all_zeroLine284
  all_zeroLine285)
  (@Verified.join (Dots.closed ∘ signed) 286 1 1
  all_zeroLine286
  all_zeroLine287)))

end XY.Square.Layers.Both.Atlas.Start
