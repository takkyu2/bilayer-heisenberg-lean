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

theorem all_zeroLine288 : Verified (Dots.closed ∘ signed) 288 1 := scanned (by decide +kernel)

theorem all_zeroLine289 : Verified (Dots.closed ∘ signed) 289 1 := scanned (by decide +kernel)

theorem all_zeroLine290 : Verified (Dots.closed ∘ signed) 290 1 := scanned (by decide +kernel)

theorem all_zeroLine291 : Verified (Dots.closed ∘ signed) 291 1 := scanned (by decide +kernel)

theorem all_zeroLine292 : Verified (Dots.closed ∘ signed) 292 1 := scanned (by decide +kernel)

theorem all_zeroLine293 : Verified (Dots.closed ∘ signed) 293 1 := scanned (by decide +kernel)

theorem all_zeroLine294 : Verified (Dots.closed ∘ signed) 294 1 := scanned (by decide +kernel)

theorem all_zeroLine295 : Verified (Dots.closed ∘ signed) 295 1 := scanned (by decide +kernel)

theorem all_zeroBlock288 : Verified (Dots.closed ∘ signed) 288 8 :=
  (@Verified.join (Dots.closed ∘ signed) 288 4 4
  (@Verified.join (Dots.closed ∘ signed) 288 2 2
  (@Verified.join (Dots.closed ∘ signed) 288 1 1
  all_zeroLine288
  all_zeroLine289)
  (@Verified.join (Dots.closed ∘ signed) 290 1 1
  all_zeroLine290
  all_zeroLine291))
  (@Verified.join (Dots.closed ∘ signed) 292 2 2
  (@Verified.join (Dots.closed ∘ signed) 292 1 1
  all_zeroLine292
  all_zeroLine293)
  (@Verified.join (Dots.closed ∘ signed) 294 1 1
  all_zeroLine294
  all_zeroLine295)))

end XY.Square.Layers.Both.Atlas.Start
