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

theorem all_zeroLine304 : Verified (Dots.closed ∘ signed) 304 1 := scanned (by decide +kernel)

theorem all_zeroLine305 : Verified (Dots.closed ∘ signed) 305 1 := scanned (by decide +kernel)

theorem all_zeroLine306 : Verified (Dots.closed ∘ signed) 306 1 := scanned (by decide +kernel)

theorem all_zeroLine307 : Verified (Dots.closed ∘ signed) 307 1 := scanned (by decide +kernel)

theorem all_zeroLine308 : Verified (Dots.closed ∘ signed) 308 1 := scanned (by decide +kernel)

theorem all_zeroLine309 : Verified (Dots.closed ∘ signed) 309 1 := scanned (by decide +kernel)

theorem all_zeroLine310 : Verified (Dots.closed ∘ signed) 310 1 := scanned (by decide +kernel)

theorem all_zeroLine311 : Verified (Dots.closed ∘ signed) 311 1 := scanned (by decide +kernel)

theorem all_zeroBlock304 : Verified (Dots.closed ∘ signed) 304 8 :=
  (@Verified.join (Dots.closed ∘ signed) 304 4 4
  (@Verified.join (Dots.closed ∘ signed) 304 2 2
  (@Verified.join (Dots.closed ∘ signed) 304 1 1
  all_zeroLine304
  all_zeroLine305)
  (@Verified.join (Dots.closed ∘ signed) 306 1 1
  all_zeroLine306
  all_zeroLine307))
  (@Verified.join (Dots.closed ∘ signed) 308 2 2
  (@Verified.join (Dots.closed ∘ signed) 308 1 1
  all_zeroLine308
  all_zeroLine309)
  (@Verified.join (Dots.closed ∘ signed) 310 1 1
  all_zeroLine310
  all_zeroLine311)))

end XY.Square.Layers.Both.Atlas.Start
