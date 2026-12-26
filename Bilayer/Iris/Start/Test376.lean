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

theorem all_zeroLine376 : Verified (Dots.closed ∘ signed) 376 1 := scanned (by decide +kernel)

theorem all_zeroLine377 : Verified (Dots.closed ∘ signed) 377 1 := scanned (by decide +kernel)

theorem all_zeroLine378 : Verified (Dots.closed ∘ signed) 378 1 := scanned (by decide +kernel)

theorem all_zeroLine379 : Verified (Dots.closed ∘ signed) 379 1 := scanned (by decide +kernel)

theorem all_zeroLine380 : Verified (Dots.closed ∘ signed) 380 1 := scanned (by decide +kernel)

theorem all_zeroLine381 : Verified (Dots.closed ∘ signed) 381 1 := scanned (by decide +kernel)

theorem all_zeroLine382 : Verified (Dots.closed ∘ signed) 382 1 := scanned (by decide +kernel)

theorem all_zeroLine383 : Verified (Dots.closed ∘ signed) 383 1 := scanned (by decide +kernel)

theorem all_zeroBlock376 : Verified (Dots.closed ∘ signed) 376 8 :=
  (@Verified.join (Dots.closed ∘ signed) 376 4 4
  (@Verified.join (Dots.closed ∘ signed) 376 2 2
  (@Verified.join (Dots.closed ∘ signed) 376 1 1
  all_zeroLine376
  all_zeroLine377)
  (@Verified.join (Dots.closed ∘ signed) 378 1 1
  all_zeroLine378
  all_zeroLine379))
  (@Verified.join (Dots.closed ∘ signed) 380 2 2
  (@Verified.join (Dots.closed ∘ signed) 380 1 1
  all_zeroLine380
  all_zeroLine381)
  (@Verified.join (Dots.closed ∘ signed) 382 1 1
  all_zeroLine382
  all_zeroLine383)))

end XY.Square.Layers.Both.Atlas.Start
