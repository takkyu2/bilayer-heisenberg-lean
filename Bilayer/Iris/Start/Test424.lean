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

theorem all_zeroLine424 : Verified (Dots.closed ∘ signed) 424 1 := scanned (by decide +kernel)

theorem all_zeroLine425 : Verified (Dots.closed ∘ signed) 425 1 := scanned (by decide +kernel)

theorem all_zeroLine426 : Verified (Dots.closed ∘ signed) 426 1 := scanned (by decide +kernel)

theorem all_zeroLine427 : Verified (Dots.closed ∘ signed) 427 1 := scanned (by decide +kernel)

theorem all_zeroLine428 : Verified (Dots.closed ∘ signed) 428 1 := scanned (by decide +kernel)

theorem all_zeroLine429 : Verified (Dots.closed ∘ signed) 429 1 := scanned (by decide +kernel)

theorem all_zeroLine430 : Verified (Dots.closed ∘ signed) 430 1 := scanned (by decide +kernel)

theorem all_zeroLine431 : Verified (Dots.closed ∘ signed) 431 1 := scanned (by decide +kernel)

theorem all_zeroBlock424 : Verified (Dots.closed ∘ signed) 424 8 :=
  (@Verified.join (Dots.closed ∘ signed) 424 4 4
  (@Verified.join (Dots.closed ∘ signed) 424 2 2
  (@Verified.join (Dots.closed ∘ signed) 424 1 1
  all_zeroLine424
  all_zeroLine425)
  (@Verified.join (Dots.closed ∘ signed) 426 1 1
  all_zeroLine426
  all_zeroLine427))
  (@Verified.join (Dots.closed ∘ signed) 428 2 2
  (@Verified.join (Dots.closed ∘ signed) 428 1 1
  all_zeroLine428
  all_zeroLine429)
  (@Verified.join (Dots.closed ∘ signed) 430 1 1
  all_zeroLine430
  all_zeroLine431)))

end XY.Square.Layers.Both.Atlas.Start
