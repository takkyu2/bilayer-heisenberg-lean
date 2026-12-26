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

theorem all_zeroLine464 : Verified (Dots.closed ∘ signed) 464 1 := scanned (by decide +kernel)

theorem all_zeroLine465 : Verified (Dots.closed ∘ signed) 465 1 := scanned (by decide +kernel)

theorem all_zeroLine466 : Verified (Dots.closed ∘ signed) 466 1 := scanned (by decide +kernel)

theorem all_zeroLine467 : Verified (Dots.closed ∘ signed) 467 1 := scanned (by decide +kernel)

theorem all_zeroLine468 : Verified (Dots.closed ∘ signed) 468 1 := scanned (by decide +kernel)

theorem all_zeroLine469 : Verified (Dots.closed ∘ signed) 469 1 := scanned (by decide +kernel)

theorem all_zeroLine470 : Verified (Dots.closed ∘ signed) 470 1 := scanned (by decide +kernel)

theorem all_zeroLine471 : Verified (Dots.closed ∘ signed) 471 1 := scanned (by decide +kernel)

theorem all_zeroBlock464 : Verified (Dots.closed ∘ signed) 464 8 :=
  (@Verified.join (Dots.closed ∘ signed) 464 4 4
  (@Verified.join (Dots.closed ∘ signed) 464 2 2
  (@Verified.join (Dots.closed ∘ signed) 464 1 1
  all_zeroLine464
  all_zeroLine465)
  (@Verified.join (Dots.closed ∘ signed) 466 1 1
  all_zeroLine466
  all_zeroLine467))
  (@Verified.join (Dots.closed ∘ signed) 468 2 2
  (@Verified.join (Dots.closed ∘ signed) 468 1 1
  all_zeroLine468
  all_zeroLine469)
  (@Verified.join (Dots.closed ∘ signed) 470 1 1
  all_zeroLine470
  all_zeroLine471)))

end XY.Square.Layers.Both.Atlas.Start
