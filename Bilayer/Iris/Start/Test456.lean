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

theorem all_zeroLine456 : Verified (Dots.closed ∘ signed) 456 1 := scanned (by decide +kernel)

theorem all_zeroLine457 : Verified (Dots.closed ∘ signed) 457 1 := scanned (by decide +kernel)

theorem all_zeroLine458 : Verified (Dots.closed ∘ signed) 458 1 := scanned (by decide +kernel)

theorem all_zeroLine459 : Verified (Dots.closed ∘ signed) 459 1 := scanned (by decide +kernel)

theorem all_zeroLine460 : Verified (Dots.closed ∘ signed) 460 1 := scanned (by decide +kernel)

theorem all_zeroLine461 : Verified (Dots.closed ∘ signed) 461 1 := scanned (by decide +kernel)

theorem all_zeroLine462 : Verified (Dots.closed ∘ signed) 462 1 := scanned (by decide +kernel)

theorem all_zeroLine463 : Verified (Dots.closed ∘ signed) 463 1 := scanned (by decide +kernel)

theorem all_zeroBlock456 : Verified (Dots.closed ∘ signed) 456 8 :=
  (@Verified.join (Dots.closed ∘ signed) 456 4 4
  (@Verified.join (Dots.closed ∘ signed) 456 2 2
  (@Verified.join (Dots.closed ∘ signed) 456 1 1
  all_zeroLine456
  all_zeroLine457)
  (@Verified.join (Dots.closed ∘ signed) 458 1 1
  all_zeroLine458
  all_zeroLine459))
  (@Verified.join (Dots.closed ∘ signed) 460 2 2
  (@Verified.join (Dots.closed ∘ signed) 460 1 1
  all_zeroLine460
  all_zeroLine461)
  (@Verified.join (Dots.closed ∘ signed) 462 1 1
  all_zeroLine462
  all_zeroLine463)))

end XY.Square.Layers.Both.Atlas.Start
