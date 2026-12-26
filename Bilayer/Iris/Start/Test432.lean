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

theorem all_zeroLine432 : Verified (Dots.closed ∘ signed) 432 1 := scanned (by decide +kernel)

theorem all_zeroLine433 : Verified (Dots.closed ∘ signed) 433 1 := scanned (by decide +kernel)

theorem all_zeroLine434 : Verified (Dots.closed ∘ signed) 434 1 := scanned (by decide +kernel)

theorem all_zeroLine435 : Verified (Dots.closed ∘ signed) 435 1 := scanned (by decide +kernel)

theorem all_zeroLine436 : Verified (Dots.closed ∘ signed) 436 1 := scanned (by decide +kernel)

theorem all_zeroLine437 : Verified (Dots.closed ∘ signed) 437 1 := scanned (by decide +kernel)

theorem all_zeroLine438 : Verified (Dots.closed ∘ signed) 438 1 := scanned (by decide +kernel)

theorem all_zeroLine439 : Verified (Dots.closed ∘ signed) 439 1 := scanned (by decide +kernel)

theorem all_zeroBlock432 : Verified (Dots.closed ∘ signed) 432 8 :=
  (@Verified.join (Dots.closed ∘ signed) 432 4 4
  (@Verified.join (Dots.closed ∘ signed) 432 2 2
  (@Verified.join (Dots.closed ∘ signed) 432 1 1
  all_zeroLine432
  all_zeroLine433)
  (@Verified.join (Dots.closed ∘ signed) 434 1 1
  all_zeroLine434
  all_zeroLine435))
  (@Verified.join (Dots.closed ∘ signed) 436 2 2
  (@Verified.join (Dots.closed ∘ signed) 436 1 1
  all_zeroLine436
  all_zeroLine437)
  (@Verified.join (Dots.closed ∘ signed) 438 1 1
  all_zeroLine438
  all_zeroLine439)))

end XY.Square.Layers.Both.Atlas.Start
