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

theorem all_zeroLine488 : Verified (Dots.closed ∘ signed) 488 1 := scanned (by decide +kernel)

theorem all_zeroLine489 : Verified (Dots.closed ∘ signed) 489 1 := scanned (by decide +kernel)

theorem all_zeroLine490 : Verified (Dots.closed ∘ signed) 490 1 := scanned (by decide +kernel)

theorem all_zeroLine491 : Verified (Dots.closed ∘ signed) 491 1 := scanned (by decide +kernel)

theorem all_zeroLine492 : Verified (Dots.closed ∘ signed) 492 1 := scanned (by decide +kernel)

theorem all_zeroLine493 : Verified (Dots.closed ∘ signed) 493 1 := scanned (by decide +kernel)

theorem all_zeroLine494 : Verified (Dots.closed ∘ signed) 494 1 := scanned (by decide +kernel)

theorem all_zeroLine495 : Verified (Dots.closed ∘ signed) 495 1 := scanned (by decide +kernel)

theorem all_zeroBlock488 : Verified (Dots.closed ∘ signed) 488 8 :=
  (@Verified.join (Dots.closed ∘ signed) 488 4 4
  (@Verified.join (Dots.closed ∘ signed) 488 2 2
  (@Verified.join (Dots.closed ∘ signed) 488 1 1
  all_zeroLine488
  all_zeroLine489)
  (@Verified.join (Dots.closed ∘ signed) 490 1 1
  all_zeroLine490
  all_zeroLine491))
  (@Verified.join (Dots.closed ∘ signed) 492 2 2
  (@Verified.join (Dots.closed ∘ signed) 492 1 1
  all_zeroLine492
  all_zeroLine493)
  (@Verified.join (Dots.closed ∘ signed) 494 1 1
  all_zeroLine494
  all_zeroLine495)))

end XY.Square.Layers.Both.Atlas.Start
