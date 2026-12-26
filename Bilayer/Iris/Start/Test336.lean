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

theorem all_zeroLine336 : Verified (Dots.closed ∘ signed) 336 1 := scanned (by decide +kernel)

theorem all_zeroLine337 : Verified (Dots.closed ∘ signed) 337 1 := scanned (by decide +kernel)

theorem all_zeroLine338 : Verified (Dots.closed ∘ signed) 338 1 := scanned (by decide +kernel)

theorem all_zeroLine339 : Verified (Dots.closed ∘ signed) 339 1 := scanned (by decide +kernel)

theorem all_zeroLine340 : Verified (Dots.closed ∘ signed) 340 1 := scanned (by decide +kernel)

theorem all_zeroLine341 : Verified (Dots.closed ∘ signed) 341 1 := scanned (by decide +kernel)

theorem all_zeroLine342 : Verified (Dots.closed ∘ signed) 342 1 := scanned (by decide +kernel)

theorem all_zeroLine343 : Verified (Dots.closed ∘ signed) 343 1 := scanned (by decide +kernel)

theorem all_zeroBlock336 : Verified (Dots.closed ∘ signed) 336 8 :=
  (@Verified.join (Dots.closed ∘ signed) 336 4 4
  (@Verified.join (Dots.closed ∘ signed) 336 2 2
  (@Verified.join (Dots.closed ∘ signed) 336 1 1
  all_zeroLine336
  all_zeroLine337)
  (@Verified.join (Dots.closed ∘ signed) 338 1 1
  all_zeroLine338
  all_zeroLine339))
  (@Verified.join (Dots.closed ∘ signed) 340 2 2
  (@Verified.join (Dots.closed ∘ signed) 340 1 1
  all_zeroLine340
  all_zeroLine341)
  (@Verified.join (Dots.closed ∘ signed) 342 1 1
  all_zeroLine342
  all_zeroLine343)))

end XY.Square.Layers.Both.Atlas.Start
