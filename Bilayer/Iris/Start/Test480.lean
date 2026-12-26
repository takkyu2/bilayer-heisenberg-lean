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

theorem all_zeroLine480 : Verified (Dots.closed ∘ signed) 480 1 := scanned (by decide +kernel)

theorem all_zeroLine481 : Verified (Dots.closed ∘ signed) 481 1 := scanned (by decide +kernel)

theorem all_zeroLine482 : Verified (Dots.closed ∘ signed) 482 1 := scanned (by decide +kernel)

theorem all_zeroLine483 : Verified (Dots.closed ∘ signed) 483 1 := scanned (by decide +kernel)

theorem all_zeroLine484 : Verified (Dots.closed ∘ signed) 484 1 := scanned (by decide +kernel)

theorem all_zeroLine485 : Verified (Dots.closed ∘ signed) 485 1 := scanned (by decide +kernel)

theorem all_zeroLine486 : Verified (Dots.closed ∘ signed) 486 1 := scanned (by decide +kernel)

theorem all_zeroLine487 : Verified (Dots.closed ∘ signed) 487 1 := scanned (by decide +kernel)

theorem all_zeroBlock480 : Verified (Dots.closed ∘ signed) 480 8 :=
  (@Verified.join (Dots.closed ∘ signed) 480 4 4
  (@Verified.join (Dots.closed ∘ signed) 480 2 2
  (@Verified.join (Dots.closed ∘ signed) 480 1 1
  all_zeroLine480
  all_zeroLine481)
  (@Verified.join (Dots.closed ∘ signed) 482 1 1
  all_zeroLine482
  all_zeroLine483))
  (@Verified.join (Dots.closed ∘ signed) 484 2 2
  (@Verified.join (Dots.closed ∘ signed) 484 1 1
  all_zeroLine484
  all_zeroLine485)
  (@Verified.join (Dots.closed ∘ signed) 486 1 1
  all_zeroLine486
  all_zeroLine487)))

end XY.Square.Layers.Both.Atlas.Start
