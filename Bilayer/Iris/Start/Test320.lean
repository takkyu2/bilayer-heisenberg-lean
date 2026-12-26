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

theorem all_zeroLine320 : Verified (Dots.closed ∘ signed) 320 1 := scanned (by decide +kernel)

theorem all_zeroLine321 : Verified (Dots.closed ∘ signed) 321 1 := scanned (by decide +kernel)

theorem all_zeroLine322 : Verified (Dots.closed ∘ signed) 322 1 := scanned (by decide +kernel)

theorem all_zeroLine323 : Verified (Dots.closed ∘ signed) 323 1 := scanned (by decide +kernel)

theorem all_zeroLine324 : Verified (Dots.closed ∘ signed) 324 1 := scanned (by decide +kernel)

theorem all_zeroLine325 : Verified (Dots.closed ∘ signed) 325 1 := scanned (by decide +kernel)

theorem all_zeroLine326 : Verified (Dots.closed ∘ signed) 326 1 := scanned (by decide +kernel)

theorem all_zeroLine327 : Verified (Dots.closed ∘ signed) 327 1 := scanned (by decide +kernel)

theorem all_zeroBlock320 : Verified (Dots.closed ∘ signed) 320 8 :=
  (@Verified.join (Dots.closed ∘ signed) 320 4 4
  (@Verified.join (Dots.closed ∘ signed) 320 2 2
  (@Verified.join (Dots.closed ∘ signed) 320 1 1
  all_zeroLine320
  all_zeroLine321)
  (@Verified.join (Dots.closed ∘ signed) 322 1 1
  all_zeroLine322
  all_zeroLine323))
  (@Verified.join (Dots.closed ∘ signed) 324 2 2
  (@Verified.join (Dots.closed ∘ signed) 324 1 1
  all_zeroLine324
  all_zeroLine325)
  (@Verified.join (Dots.closed ∘ signed) 326 1 1
  all_zeroLine326
  all_zeroLine327)))

end XY.Square.Layers.Both.Atlas.Start
