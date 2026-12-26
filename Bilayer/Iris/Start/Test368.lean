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

theorem all_zeroLine368 : Verified (Dots.closed ∘ signed) 368 1 := scanned (by decide +kernel)

theorem all_zeroLine369 : Verified (Dots.closed ∘ signed) 369 1 := scanned (by decide +kernel)

theorem all_zeroLine370 : Verified (Dots.closed ∘ signed) 370 1 := scanned (by decide +kernel)

theorem all_zeroLine371 : Verified (Dots.closed ∘ signed) 371 1 := scanned (by decide +kernel)

theorem all_zeroLine372 : Verified (Dots.closed ∘ signed) 372 1 := scanned (by decide +kernel)

theorem all_zeroLine373 : Verified (Dots.closed ∘ signed) 373 1 := scanned (by decide +kernel)

theorem all_zeroLine374 : Verified (Dots.closed ∘ signed) 374 1 := scanned (by decide +kernel)

theorem all_zeroLine375 : Verified (Dots.closed ∘ signed) 375 1 := scanned (by decide +kernel)

theorem all_zeroBlock368 : Verified (Dots.closed ∘ signed) 368 8 :=
  (@Verified.join (Dots.closed ∘ signed) 368 4 4
  (@Verified.join (Dots.closed ∘ signed) 368 2 2
  (@Verified.join (Dots.closed ∘ signed) 368 1 1
  all_zeroLine368
  all_zeroLine369)
  (@Verified.join (Dots.closed ∘ signed) 370 1 1
  all_zeroLine370
  all_zeroLine371))
  (@Verified.join (Dots.closed ∘ signed) 372 2 2
  (@Verified.join (Dots.closed ∘ signed) 372 1 1
  all_zeroLine372
  all_zeroLine373)
  (@Verified.join (Dots.closed ∘ signed) 374 1 1
  all_zeroLine374
  all_zeroLine375)))

end XY.Square.Layers.Both.Atlas.Start
