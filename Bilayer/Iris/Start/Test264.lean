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

theorem all_zeroLine264 : Verified (Dots.closed ∘ signed) 264 1 := scanned (by decide +kernel)

theorem all_zeroLine265 : Verified (Dots.closed ∘ signed) 265 1 := scanned (by decide +kernel)

theorem all_zeroLine266 : Verified (Dots.closed ∘ signed) 266 1 := scanned (by decide +kernel)

theorem all_zeroLine267 : Verified (Dots.closed ∘ signed) 267 1 := scanned (by decide +kernel)

theorem all_zeroLine268 : Verified (Dots.closed ∘ signed) 268 1 := scanned (by decide +kernel)

theorem all_zeroLine269 : Verified (Dots.closed ∘ signed) 269 1 := scanned (by decide +kernel)

theorem all_zeroLine270 : Verified (Dots.closed ∘ signed) 270 1 := scanned (by decide +kernel)

theorem all_zeroLine271 : Verified (Dots.closed ∘ signed) 271 1 := scanned (by decide +kernel)

theorem all_zeroBlock264 : Verified (Dots.closed ∘ signed) 264 8 :=
  (@Verified.join (Dots.closed ∘ signed) 264 4 4
  (@Verified.join (Dots.closed ∘ signed) 264 2 2
  (@Verified.join (Dots.closed ∘ signed) 264 1 1
  all_zeroLine264
  all_zeroLine265)
  (@Verified.join (Dots.closed ∘ signed) 266 1 1
  all_zeroLine266
  all_zeroLine267))
  (@Verified.join (Dots.closed ∘ signed) 268 2 2
  (@Verified.join (Dots.closed ∘ signed) 268 1 1
  all_zeroLine268
  all_zeroLine269)
  (@Verified.join (Dots.closed ∘ signed) 270 1 1
  all_zeroLine270
  all_zeroLine271)))

end XY.Square.Layers.Both.Atlas.Start
