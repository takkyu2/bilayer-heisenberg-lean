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

theorem all_zeroLine272 : Verified (Dots.closed ∘ signed) 272 1 := scanned (by decide +kernel)

theorem all_zeroLine273 : Verified (Dots.closed ∘ signed) 273 1 := scanned (by decide +kernel)

theorem all_zeroLine274 : Verified (Dots.closed ∘ signed) 274 1 := scanned (by decide +kernel)

theorem all_zeroLine275 : Verified (Dots.closed ∘ signed) 275 1 := scanned (by decide +kernel)

theorem all_zeroLine276 : Verified (Dots.closed ∘ signed) 276 1 := scanned (by decide +kernel)

theorem all_zeroLine277 : Verified (Dots.closed ∘ signed) 277 1 := scanned (by decide +kernel)

theorem all_zeroLine278 : Verified (Dots.closed ∘ signed) 278 1 := scanned (by decide +kernel)

theorem all_zeroLine279 : Verified (Dots.closed ∘ signed) 279 1 := scanned (by decide +kernel)

theorem all_zeroBlock272 : Verified (Dots.closed ∘ signed) 272 8 :=
  (@Verified.join (Dots.closed ∘ signed) 272 4 4
  (@Verified.join (Dots.closed ∘ signed) 272 2 2
  (@Verified.join (Dots.closed ∘ signed) 272 1 1
  all_zeroLine272
  all_zeroLine273)
  (@Verified.join (Dots.closed ∘ signed) 274 1 1
  all_zeroLine274
  all_zeroLine275))
  (@Verified.join (Dots.closed ∘ signed) 276 2 2
  (@Verified.join (Dots.closed ∘ signed) 276 1 1
  all_zeroLine276
  all_zeroLine277)
  (@Verified.join (Dots.closed ∘ signed) 278 1 1
  all_zeroLine278
  all_zeroLine279)))

end XY.Square.Layers.Both.Atlas.Start
