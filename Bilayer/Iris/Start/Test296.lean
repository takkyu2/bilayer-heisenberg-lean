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

theorem all_zeroLine296 : Verified (Dots.closed ∘ signed) 296 1 := scanned (by decide +kernel)

theorem all_zeroLine297 : Verified (Dots.closed ∘ signed) 297 1 := scanned (by decide +kernel)

theorem all_zeroLine298 : Verified (Dots.closed ∘ signed) 298 1 := scanned (by decide +kernel)

theorem all_zeroLine299 : Verified (Dots.closed ∘ signed) 299 1 := scanned (by decide +kernel)

theorem all_zeroLine300 : Verified (Dots.closed ∘ signed) 300 1 := scanned (by decide +kernel)

theorem all_zeroLine301 : Verified (Dots.closed ∘ signed) 301 1 := scanned (by decide +kernel)

theorem all_zeroLine302 : Verified (Dots.closed ∘ signed) 302 1 := scanned (by decide +kernel)

theorem all_zeroLine303 : Verified (Dots.closed ∘ signed) 303 1 := scanned (by decide +kernel)

theorem all_zeroBlock296 : Verified (Dots.closed ∘ signed) 296 8 :=
  (@Verified.join (Dots.closed ∘ signed) 296 4 4
  (@Verified.join (Dots.closed ∘ signed) 296 2 2
  (@Verified.join (Dots.closed ∘ signed) 296 1 1
  all_zeroLine296
  all_zeroLine297)
  (@Verified.join (Dots.closed ∘ signed) 298 1 1
  all_zeroLine298
  all_zeroLine299))
  (@Verified.join (Dots.closed ∘ signed) 300 2 2
  (@Verified.join (Dots.closed ∘ signed) 300 1 1
  all_zeroLine300
  all_zeroLine301)
  (@Verified.join (Dots.closed ∘ signed) 302 1 1
  all_zeroLine302
  all_zeroLine303)))

end XY.Square.Layers.Both.Atlas.Start
