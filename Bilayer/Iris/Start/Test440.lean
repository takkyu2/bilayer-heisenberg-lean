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

theorem all_zeroLine440 : Verified (Dots.closed ∘ signed) 440 1 := scanned (by decide +kernel)

theorem all_zeroLine441 : Verified (Dots.closed ∘ signed) 441 1 := scanned (by decide +kernel)

theorem all_zeroLine442 : Verified (Dots.closed ∘ signed) 442 1 := scanned (by decide +kernel)

theorem all_zeroLine443 : Verified (Dots.closed ∘ signed) 443 1 := scanned (by decide +kernel)

theorem all_zeroLine444 : Verified (Dots.closed ∘ signed) 444 1 := scanned (by decide +kernel)

theorem all_zeroLine445 : Verified (Dots.closed ∘ signed) 445 1 := scanned (by decide +kernel)

theorem all_zeroLine446 : Verified (Dots.closed ∘ signed) 446 1 := scanned (by decide +kernel)

theorem all_zeroLine447 : Verified (Dots.closed ∘ signed) 447 1 := scanned (by decide +kernel)

theorem all_zeroBlock440 : Verified (Dots.closed ∘ signed) 440 8 :=
  (@Verified.join (Dots.closed ∘ signed) 440 4 4
  (@Verified.join (Dots.closed ∘ signed) 440 2 2
  (@Verified.join (Dots.closed ∘ signed) 440 1 1
  all_zeroLine440
  all_zeroLine441)
  (@Verified.join (Dots.closed ∘ signed) 442 1 1
  all_zeroLine442
  all_zeroLine443))
  (@Verified.join (Dots.closed ∘ signed) 444 2 2
  (@Verified.join (Dots.closed ∘ signed) 444 1 1
  all_zeroLine444
  all_zeroLine445)
  (@Verified.join (Dots.closed ∘ signed) 446 1 1
  all_zeroLine446
  all_zeroLine447)))

end XY.Square.Layers.Both.Atlas.Start
