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

theorem all_zeroLine312 : Verified (Dots.closed ∘ signed) 312 1 := scanned (by decide +kernel)

theorem all_zeroLine313 : Verified (Dots.closed ∘ signed) 313 1 := scanned (by decide +kernel)

theorem all_zeroLine314 : Verified (Dots.closed ∘ signed) 314 1 := scanned (by decide +kernel)

theorem all_zeroLine315 : Verified (Dots.closed ∘ signed) 315 1 := scanned (by decide +kernel)

theorem all_zeroLine316 : Verified (Dots.closed ∘ signed) 316 1 := scanned (by decide +kernel)

theorem all_zeroLine317 : Verified (Dots.closed ∘ signed) 317 1 := scanned (by decide +kernel)

theorem all_zeroLine318 : Verified (Dots.closed ∘ signed) 318 1 := scanned (by decide +kernel)

theorem all_zeroLine319 : Verified (Dots.closed ∘ signed) 319 1 := scanned (by decide +kernel)

theorem all_zeroBlock312 : Verified (Dots.closed ∘ signed) 312 8 :=
  (@Verified.join (Dots.closed ∘ signed) 312 4 4
  (@Verified.join (Dots.closed ∘ signed) 312 2 2
  (@Verified.join (Dots.closed ∘ signed) 312 1 1
  all_zeroLine312
  all_zeroLine313)
  (@Verified.join (Dots.closed ∘ signed) 314 1 1
  all_zeroLine314
  all_zeroLine315))
  (@Verified.join (Dots.closed ∘ signed) 316 2 2
  (@Verified.join (Dots.closed ∘ signed) 316 1 1
  all_zeroLine316
  all_zeroLine317)
  (@Verified.join (Dots.closed ∘ signed) 318 1 1
  all_zeroLine318
  all_zeroLine319)))

end XY.Square.Layers.Both.Atlas.Start
