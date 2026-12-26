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

theorem all_zeroLine360 : Verified (Dots.closed ∘ signed) 360 1 := scanned (by decide +kernel)

theorem all_zeroLine361 : Verified (Dots.closed ∘ signed) 361 1 := scanned (by decide +kernel)

theorem all_zeroLine362 : Verified (Dots.closed ∘ signed) 362 1 := scanned (by decide +kernel)

theorem all_zeroLine363 : Verified (Dots.closed ∘ signed) 363 1 := scanned (by decide +kernel)

theorem all_zeroLine364 : Verified (Dots.closed ∘ signed) 364 1 := scanned (by decide +kernel)

theorem all_zeroLine365 : Verified (Dots.closed ∘ signed) 365 1 := scanned (by decide +kernel)

theorem all_zeroLine366 : Verified (Dots.closed ∘ signed) 366 1 := scanned (by decide +kernel)

theorem all_zeroLine367 : Verified (Dots.closed ∘ signed) 367 1 := scanned (by decide +kernel)

theorem all_zeroBlock360 : Verified (Dots.closed ∘ signed) 360 8 :=
  (@Verified.join (Dots.closed ∘ signed) 360 4 4
  (@Verified.join (Dots.closed ∘ signed) 360 2 2
  (@Verified.join (Dots.closed ∘ signed) 360 1 1
  all_zeroLine360
  all_zeroLine361)
  (@Verified.join (Dots.closed ∘ signed) 362 1 1
  all_zeroLine362
  all_zeroLine363))
  (@Verified.join (Dots.closed ∘ signed) 364 2 2
  (@Verified.join (Dots.closed ∘ signed) 364 1 1
  all_zeroLine364
  all_zeroLine365)
  (@Verified.join (Dots.closed ∘ signed) 366 1 1
  all_zeroLine366
  all_zeroLine367)))

end XY.Square.Layers.Both.Atlas.Start
