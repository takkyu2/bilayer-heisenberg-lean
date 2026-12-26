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

theorem all_zeroLine400 : Verified (Dots.closed ∘ signed) 400 1 := scanned (by decide +kernel)

theorem all_zeroLine401 : Verified (Dots.closed ∘ signed) 401 1 := scanned (by decide +kernel)

theorem all_zeroLine402 : Verified (Dots.closed ∘ signed) 402 1 := scanned (by decide +kernel)

theorem all_zeroLine403 : Verified (Dots.closed ∘ signed) 403 1 := scanned (by decide +kernel)

theorem all_zeroLine404 : Verified (Dots.closed ∘ signed) 404 1 := scanned (by decide +kernel)

theorem all_zeroLine405 : Verified (Dots.closed ∘ signed) 405 1 := scanned (by decide +kernel)

theorem all_zeroLine406 : Verified (Dots.closed ∘ signed) 406 1 := scanned (by decide +kernel)

theorem all_zeroLine407 : Verified (Dots.closed ∘ signed) 407 1 := scanned (by decide +kernel)

theorem all_zeroBlock400 : Verified (Dots.closed ∘ signed) 400 8 :=
  (@Verified.join (Dots.closed ∘ signed) 400 4 4
  (@Verified.join (Dots.closed ∘ signed) 400 2 2
  (@Verified.join (Dots.closed ∘ signed) 400 1 1
  all_zeroLine400
  all_zeroLine401)
  (@Verified.join (Dots.closed ∘ signed) 402 1 1
  all_zeroLine402
  all_zeroLine403))
  (@Verified.join (Dots.closed ∘ signed) 404 2 2
  (@Verified.join (Dots.closed ∘ signed) 404 1 1
  all_zeroLine404
  all_zeroLine405)
  (@Verified.join (Dots.closed ∘ signed) 406 1 1
  all_zeroLine406
  all_zeroLine407)))

end XY.Square.Layers.Both.Atlas.Start
