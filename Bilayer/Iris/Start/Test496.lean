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

theorem all_zeroLine496 : Verified (Dots.closed ∘ signed) 496 1 := scanned (by decide +kernel)

theorem all_zeroLine497 : Verified (Dots.closed ∘ signed) 497 1 := scanned (by decide +kernel)

theorem all_zeroLine498 : Verified (Dots.closed ∘ signed) 498 1 := scanned (by decide +kernel)

theorem all_zeroLine499 : Verified (Dots.closed ∘ signed) 499 1 := scanned (by decide +kernel)

theorem all_zeroLine500 : Verified (Dots.closed ∘ signed) 500 1 := scanned (by decide +kernel)

theorem all_zeroLine501 : Verified (Dots.closed ∘ signed) 501 1 := scanned (by decide +kernel)

theorem all_zeroLine502 : Verified (Dots.closed ∘ signed) 502 1 := scanned (by decide +kernel)

theorem all_zeroLine503 : Verified (Dots.closed ∘ signed) 503 1 := scanned (by decide +kernel)

theorem all_zeroBlock496 : Verified (Dots.closed ∘ signed) 496 8 :=
  (@Verified.join (Dots.closed ∘ signed) 496 4 4
  (@Verified.join (Dots.closed ∘ signed) 496 2 2
  (@Verified.join (Dots.closed ∘ signed) 496 1 1
  all_zeroLine496
  all_zeroLine497)
  (@Verified.join (Dots.closed ∘ signed) 498 1 1
  all_zeroLine498
  all_zeroLine499))
  (@Verified.join (Dots.closed ∘ signed) 500 2 2
  (@Verified.join (Dots.closed ∘ signed) 500 1 1
  all_zeroLine500
  all_zeroLine501)
  (@Verified.join (Dots.closed ∘ signed) 502 1 1
  all_zeroLine502
  all_zeroLine503)))

end XY.Square.Layers.Both.Atlas.Start
