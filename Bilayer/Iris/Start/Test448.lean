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

theorem all_zeroLine448 : Verified (Dots.closed ∘ signed) 448 1 := scanned (by decide +kernel)

theorem all_zeroLine449 : Verified (Dots.closed ∘ signed) 449 1 := scanned (by decide +kernel)

theorem all_zeroLine450 : Verified (Dots.closed ∘ signed) 450 1 := scanned (by decide +kernel)

theorem all_zeroLine451 : Verified (Dots.closed ∘ signed) 451 1 := scanned (by decide +kernel)

theorem all_zeroLine452 : Verified (Dots.closed ∘ signed) 452 1 := scanned (by decide +kernel)

theorem all_zeroLine453 : Verified (Dots.closed ∘ signed) 453 1 := scanned (by decide +kernel)

theorem all_zeroLine454 : Verified (Dots.closed ∘ signed) 454 1 := scanned (by decide +kernel)

theorem all_zeroLine455 : Verified (Dots.closed ∘ signed) 455 1 := scanned (by decide +kernel)

theorem all_zeroBlock448 : Verified (Dots.closed ∘ signed) 448 8 :=
  (@Verified.join (Dots.closed ∘ signed) 448 4 4
  (@Verified.join (Dots.closed ∘ signed) 448 2 2
  (@Verified.join (Dots.closed ∘ signed) 448 1 1
  all_zeroLine448
  all_zeroLine449)
  (@Verified.join (Dots.closed ∘ signed) 450 1 1
  all_zeroLine450
  all_zeroLine451))
  (@Verified.join (Dots.closed ∘ signed) 452 2 2
  (@Verified.join (Dots.closed ∘ signed) 452 1 1
  all_zeroLine452
  all_zeroLine453)
  (@Verified.join (Dots.closed ∘ signed) 454 1 1
  all_zeroLine454
  all_zeroLine455)))

end XY.Square.Layers.Both.Atlas.Start
