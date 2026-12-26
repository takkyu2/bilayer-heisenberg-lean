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

theorem all_zeroLine504 : Verified (Dots.closed ∘ signed) 504 1 := scanned (by decide +kernel)

theorem all_zeroLine505 : Verified (Dots.closed ∘ signed) 505 1 := scanned (by decide +kernel)

theorem all_zeroLine506 : Verified (Dots.closed ∘ signed) 506 1 := scanned (by decide +kernel)

theorem all_zeroLine507 : Verified (Dots.closed ∘ signed) 507 1 := scanned (by decide +kernel)

theorem all_zeroLine508 : Verified (Dots.closed ∘ signed) 508 1 := scanned (by decide +kernel)

theorem all_zeroLine509 : Verified (Dots.closed ∘ signed) 509 1 := scanned (by decide +kernel)

theorem all_zeroLine510 : Verified (Dots.closed ∘ signed) 510 1 := scanned (by decide +kernel)

theorem all_zeroLine511 : Verified (Dots.closed ∘ signed) 511 1 := scanned (by decide +kernel)

theorem all_zeroBlock504 : Verified (Dots.closed ∘ signed) 504 8 :=
  (@Verified.join (Dots.closed ∘ signed) 504 4 4
  (@Verified.join (Dots.closed ∘ signed) 504 2 2
  (@Verified.join (Dots.closed ∘ signed) 504 1 1
  all_zeroLine504
  all_zeroLine505)
  (@Verified.join (Dots.closed ∘ signed) 506 1 1
  all_zeroLine506
  all_zeroLine507))
  (@Verified.join (Dots.closed ∘ signed) 508 2 2
  (@Verified.join (Dots.closed ∘ signed) 508 1 1
  all_zeroLine508
  all_zeroLine509)
  (@Verified.join (Dots.closed ∘ signed) 510 1 1
  all_zeroLine510
  all_zeroLine511)))

end XY.Square.Layers.Both.Atlas.Start
