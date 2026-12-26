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

theorem all_zeroLine472 : Verified (Dots.closed ∘ signed) 472 1 := scanned (by decide +kernel)

theorem all_zeroLine473 : Verified (Dots.closed ∘ signed) 473 1 := scanned (by decide +kernel)

theorem all_zeroLine474 : Verified (Dots.closed ∘ signed) 474 1 := scanned (by decide +kernel)

theorem all_zeroLine475 : Verified (Dots.closed ∘ signed) 475 1 := scanned (by decide +kernel)

theorem all_zeroLine476 : Verified (Dots.closed ∘ signed) 476 1 := scanned (by decide +kernel)

theorem all_zeroLine477 : Verified (Dots.closed ∘ signed) 477 1 := scanned (by decide +kernel)

theorem all_zeroLine478 : Verified (Dots.closed ∘ signed) 478 1 := scanned (by decide +kernel)

theorem all_zeroLine479 : Verified (Dots.closed ∘ signed) 479 1 := scanned (by decide +kernel)

theorem all_zeroBlock472 : Verified (Dots.closed ∘ signed) 472 8 :=
  (@Verified.join (Dots.closed ∘ signed) 472 4 4
  (@Verified.join (Dots.closed ∘ signed) 472 2 2
  (@Verified.join (Dots.closed ∘ signed) 472 1 1
  all_zeroLine472
  all_zeroLine473)
  (@Verified.join (Dots.closed ∘ signed) 474 1 1
  all_zeroLine474
  all_zeroLine475))
  (@Verified.join (Dots.closed ∘ signed) 476 2 2
  (@Verified.join (Dots.closed ∘ signed) 476 1 1
  all_zeroLine476
  all_zeroLine477)
  (@Verified.join (Dots.closed ∘ signed) 478 1 1
  all_zeroLine478
  all_zeroLine479)))

end XY.Square.Layers.Both.Atlas.Start
