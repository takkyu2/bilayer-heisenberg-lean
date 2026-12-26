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

theorem all_zeroLine408 : Verified (Dots.closed ∘ signed) 408 1 := scanned (by decide +kernel)

theorem all_zeroLine409 : Verified (Dots.closed ∘ signed) 409 1 := scanned (by decide +kernel)

theorem all_zeroLine410 : Verified (Dots.closed ∘ signed) 410 1 := scanned (by decide +kernel)

theorem all_zeroLine411 : Verified (Dots.closed ∘ signed) 411 1 := scanned (by decide +kernel)

theorem all_zeroLine412 : Verified (Dots.closed ∘ signed) 412 1 := scanned (by decide +kernel)

theorem all_zeroLine413 : Verified (Dots.closed ∘ signed) 413 1 := scanned (by decide +kernel)

theorem all_zeroLine414 : Verified (Dots.closed ∘ signed) 414 1 := scanned (by decide +kernel)

theorem all_zeroLine415 : Verified (Dots.closed ∘ signed) 415 1 := scanned (by decide +kernel)

theorem all_zeroBlock408 : Verified (Dots.closed ∘ signed) 408 8 :=
  (@Verified.join (Dots.closed ∘ signed) 408 4 4
  (@Verified.join (Dots.closed ∘ signed) 408 2 2
  (@Verified.join (Dots.closed ∘ signed) 408 1 1
  all_zeroLine408
  all_zeroLine409)
  (@Verified.join (Dots.closed ∘ signed) 410 1 1
  all_zeroLine410
  all_zeroLine411))
  (@Verified.join (Dots.closed ∘ signed) 412 2 2
  (@Verified.join (Dots.closed ∘ signed) 412 1 1
  all_zeroLine412
  all_zeroLine413)
  (@Verified.join (Dots.closed ∘ signed) 414 1 1
  all_zeroLine414
  all_zeroLine415)))

end XY.Square.Layers.Both.Atlas.Start
