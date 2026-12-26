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

theorem all_zeroLine392 : Verified (Dots.closed ∘ signed) 392 1 := scanned (by decide +kernel)

theorem all_zeroLine393 : Verified (Dots.closed ∘ signed) 393 1 := scanned (by decide +kernel)

theorem all_zeroLine394 : Verified (Dots.closed ∘ signed) 394 1 := scanned (by decide +kernel)

theorem all_zeroLine395 : Verified (Dots.closed ∘ signed) 395 1 := scanned (by decide +kernel)

theorem all_zeroLine396 : Verified (Dots.closed ∘ signed) 396 1 := scanned (by decide +kernel)

theorem all_zeroLine397 : Verified (Dots.closed ∘ signed) 397 1 := scanned (by decide +kernel)

theorem all_zeroLine398 : Verified (Dots.closed ∘ signed) 398 1 := scanned (by decide +kernel)

theorem all_zeroLine399 : Verified (Dots.closed ∘ signed) 399 1 := scanned (by decide +kernel)

theorem all_zeroBlock392 : Verified (Dots.closed ∘ signed) 392 8 :=
  (@Verified.join (Dots.closed ∘ signed) 392 4 4
  (@Verified.join (Dots.closed ∘ signed) 392 2 2
  (@Verified.join (Dots.closed ∘ signed) 392 1 1
  all_zeroLine392
  all_zeroLine393)
  (@Verified.join (Dots.closed ∘ signed) 394 1 1
  all_zeroLine394
  all_zeroLine395))
  (@Verified.join (Dots.closed ∘ signed) 396 2 2
  (@Verified.join (Dots.closed ∘ signed) 396 1 1
  all_zeroLine396
  all_zeroLine397)
  (@Verified.join (Dots.closed ∘ signed) 398 1 1
  all_zeroLine398
  all_zeroLine399)))

end XY.Square.Layers.Both.Atlas.Start
