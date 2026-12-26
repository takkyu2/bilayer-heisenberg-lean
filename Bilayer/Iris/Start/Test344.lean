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

theorem all_zeroLine344 : Verified (Dots.closed ∘ signed) 344 1 := scanned (by decide +kernel)

theorem all_zeroLine345 : Verified (Dots.closed ∘ signed) 345 1 := scanned (by decide +kernel)

theorem all_zeroLine346 : Verified (Dots.closed ∘ signed) 346 1 := scanned (by decide +kernel)

theorem all_zeroLine347 : Verified (Dots.closed ∘ signed) 347 1 := scanned (by decide +kernel)

theorem all_zeroLine348 : Verified (Dots.closed ∘ signed) 348 1 := scanned (by decide +kernel)

theorem all_zeroLine349 : Verified (Dots.closed ∘ signed) 349 1 := scanned (by decide +kernel)

theorem all_zeroLine350 : Verified (Dots.closed ∘ signed) 350 1 := scanned (by decide +kernel)

theorem all_zeroLine351 : Verified (Dots.closed ∘ signed) 351 1 := scanned (by decide +kernel)

theorem all_zeroBlock344 : Verified (Dots.closed ∘ signed) 344 8 :=
  (@Verified.join (Dots.closed ∘ signed) 344 4 4
  (@Verified.join (Dots.closed ∘ signed) 344 2 2
  (@Verified.join (Dots.closed ∘ signed) 344 1 1
  all_zeroLine344
  all_zeroLine345)
  (@Verified.join (Dots.closed ∘ signed) 346 1 1
  all_zeroLine346
  all_zeroLine347))
  (@Verified.join (Dots.closed ∘ signed) 348 2 2
  (@Verified.join (Dots.closed ∘ signed) 348 1 1
  all_zeroLine348
  all_zeroLine349)
  (@Verified.join (Dots.closed ∘ signed) 350 1 1
  all_zeroLine350
  all_zeroLine351)))

end XY.Square.Layers.Both.Atlas.Start
