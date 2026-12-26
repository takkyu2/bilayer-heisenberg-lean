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

theorem all_zeroLine416 : Verified (Dots.closed ∘ signed) 416 1 := scanned (by decide +kernel)

theorem all_zeroLine417 : Verified (Dots.closed ∘ signed) 417 1 := scanned (by decide +kernel)

theorem all_zeroLine418 : Verified (Dots.closed ∘ signed) 418 1 := scanned (by decide +kernel)

theorem all_zeroLine419 : Verified (Dots.closed ∘ signed) 419 1 := scanned (by decide +kernel)

theorem all_zeroLine420 : Verified (Dots.closed ∘ signed) 420 1 := scanned (by decide +kernel)

theorem all_zeroLine421 : Verified (Dots.closed ∘ signed) 421 1 := scanned (by decide +kernel)

theorem all_zeroLine422 : Verified (Dots.closed ∘ signed) 422 1 := scanned (by decide +kernel)

theorem all_zeroLine423 : Verified (Dots.closed ∘ signed) 423 1 := scanned (by decide +kernel)

theorem all_zeroBlock416 : Verified (Dots.closed ∘ signed) 416 8 :=
  (@Verified.join (Dots.closed ∘ signed) 416 4 4
  (@Verified.join (Dots.closed ∘ signed) 416 2 2
  (@Verified.join (Dots.closed ∘ signed) 416 1 1
  all_zeroLine416
  all_zeroLine417)
  (@Verified.join (Dots.closed ∘ signed) 418 1 1
  all_zeroLine418
  all_zeroLine419))
  (@Verified.join (Dots.closed ∘ signed) 420 2 2
  (@Verified.join (Dots.closed ∘ signed) 420 1 1
  all_zeroLine420
  all_zeroLine421)
  (@Verified.join (Dots.closed ∘ signed) 422 1 1
  all_zeroLine422
  all_zeroLine423)))

end XY.Square.Layers.Both.Atlas.Start
