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

theorem all_zeroLine352 : Verified (Dots.closed ∘ signed) 352 1 := scanned (by decide +kernel)

theorem all_zeroLine353 : Verified (Dots.closed ∘ signed) 353 1 := scanned (by decide +kernel)

theorem all_zeroLine354 : Verified (Dots.closed ∘ signed) 354 1 := scanned (by decide +kernel)

theorem all_zeroLine355 : Verified (Dots.closed ∘ signed) 355 1 := scanned (by decide +kernel)

theorem all_zeroLine356 : Verified (Dots.closed ∘ signed) 356 1 := scanned (by decide +kernel)

theorem all_zeroLine357 : Verified (Dots.closed ∘ signed) 357 1 := scanned (by decide +kernel)

theorem all_zeroLine358 : Verified (Dots.closed ∘ signed) 358 1 := scanned (by decide +kernel)

theorem all_zeroLine359 : Verified (Dots.closed ∘ signed) 359 1 := scanned (by decide +kernel)

theorem all_zeroBlock352 : Verified (Dots.closed ∘ signed) 352 8 :=
  (@Verified.join (Dots.closed ∘ signed) 352 4 4
  (@Verified.join (Dots.closed ∘ signed) 352 2 2
  (@Verified.join (Dots.closed ∘ signed) 352 1 1
  all_zeroLine352
  all_zeroLine353)
  (@Verified.join (Dots.closed ∘ signed) 354 1 1
  all_zeroLine354
  all_zeroLine355))
  (@Verified.join (Dots.closed ∘ signed) 356 2 2
  (@Verified.join (Dots.closed ∘ signed) 356 1 1
  all_zeroLine356
  all_zeroLine357)
  (@Verified.join (Dots.closed ∘ signed) 358 1 1
  all_zeroLine358
  all_zeroLine359)))

end XY.Square.Layers.Both.Atlas.Start
