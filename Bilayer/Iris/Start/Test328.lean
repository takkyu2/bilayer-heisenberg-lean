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

theorem all_zeroLine328 : Verified (Dots.closed ∘ signed) 328 1 := scanned (by decide +kernel)

theorem all_zeroLine329 : Verified (Dots.closed ∘ signed) 329 1 := scanned (by decide +kernel)

theorem all_zeroLine330 : Verified (Dots.closed ∘ signed) 330 1 := scanned (by decide +kernel)

theorem all_zeroLine331 : Verified (Dots.closed ∘ signed) 331 1 := scanned (by decide +kernel)

theorem all_zeroLine332 : Verified (Dots.closed ∘ signed) 332 1 := scanned (by decide +kernel)

theorem all_zeroLine333 : Verified (Dots.closed ∘ signed) 333 1 := scanned (by decide +kernel)

theorem all_zeroLine334 : Verified (Dots.closed ∘ signed) 334 1 := scanned (by decide +kernel)

theorem all_zeroLine335 : Verified (Dots.closed ∘ signed) 335 1 := scanned (by decide +kernel)

theorem all_zeroBlock328 : Verified (Dots.closed ∘ signed) 328 8 :=
  (@Verified.join (Dots.closed ∘ signed) 328 4 4
  (@Verified.join (Dots.closed ∘ signed) 328 2 2
  (@Verified.join (Dots.closed ∘ signed) 328 1 1
  all_zeroLine328
  all_zeroLine329)
  (@Verified.join (Dots.closed ∘ signed) 330 1 1
  all_zeroLine330
  all_zeroLine331))
  (@Verified.join (Dots.closed ∘ signed) 332 2 2
  (@Verified.join (Dots.closed ∘ signed) 332 1 1
  all_zeroLine332
  all_zeroLine333)
  (@Verified.join (Dots.closed ∘ signed) 334 1 1
  all_zeroLine334
  all_zeroLine335)))

end XY.Square.Layers.Both.Atlas.Start
