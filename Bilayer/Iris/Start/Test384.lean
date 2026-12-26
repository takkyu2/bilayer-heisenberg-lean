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

theorem all_zeroLine384 : Verified (Dots.closed ∘ signed) 384 1 := scanned (by decide +kernel)

theorem all_zeroLine385 : Verified (Dots.closed ∘ signed) 385 1 := scanned (by decide +kernel)

theorem all_zeroLine386 : Verified (Dots.closed ∘ signed) 386 1 := scanned (by decide +kernel)

theorem all_zeroLine387 : Verified (Dots.closed ∘ signed) 387 1 := scanned (by decide +kernel)

theorem all_zeroLine388 : Verified (Dots.closed ∘ signed) 388 1 := scanned (by decide +kernel)

theorem all_zeroLine389 : Verified (Dots.closed ∘ signed) 389 1 := scanned (by decide +kernel)

theorem all_zeroLine390 : Verified (Dots.closed ∘ signed) 390 1 := scanned (by decide +kernel)

theorem all_zeroLine391 : Verified (Dots.closed ∘ signed) 391 1 := scanned (by decide +kernel)

theorem all_zeroBlock384 : Verified (Dots.closed ∘ signed) 384 8 :=
  (@Verified.join (Dots.closed ∘ signed) 384 4 4
  (@Verified.join (Dots.closed ∘ signed) 384 2 2
  (@Verified.join (Dots.closed ∘ signed) 384 1 1
  all_zeroLine384
  all_zeroLine385)
  (@Verified.join (Dots.closed ∘ signed) 386 1 1
  all_zeroLine386
  all_zeroLine387))
  (@Verified.join (Dots.closed ∘ signed) 388 2 2
  (@Verified.join (Dots.closed ∘ signed) 388 1 1
  all_zeroLine388
  all_zeroLine389)
  (@Verified.join (Dots.closed ∘ signed) 390 1 1
  all_zeroLine390
  all_zeroLine391)))

end XY.Square.Layers.Both.Atlas.Start
