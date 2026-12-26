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

theorem all_zeroLine32 : Verified (Dots.closed ∘ signed) 32 1 := scanned (by decide +kernel)

theorem all_zeroLine33 : Verified (Dots.closed ∘ signed) 33 1 := scanned (by decide +kernel)

theorem all_zeroLine34 : Verified (Dots.closed ∘ signed) 34 1 := scanned (by decide +kernel)

theorem all_zeroLine35 : Verified (Dots.closed ∘ signed) 35 1 := scanned (by decide +kernel)

theorem all_zeroLine36 : Verified (Dots.closed ∘ signed) 36 1 := scanned (by decide +kernel)

theorem all_zeroLine37 : Verified (Dots.closed ∘ signed) 37 1 := scanned (by decide +kernel)

theorem all_zeroLine38 : Verified (Dots.closed ∘ signed) 38 1 := scanned (by decide +kernel)

theorem all_zeroLine39 : Verified (Dots.closed ∘ signed) 39 1 := scanned (by decide +kernel)

theorem all_zeroBlock32 : Verified (Dots.closed ∘ signed) 32 8 :=
  (@Verified.join (Dots.closed ∘ signed) 32 4 4
  (@Verified.join (Dots.closed ∘ signed) 32 2 2
  (@Verified.join (Dots.closed ∘ signed) 32 1 1
  all_zeroLine32
  all_zeroLine33)
  (@Verified.join (Dots.closed ∘ signed) 34 1 1
  all_zeroLine34
  all_zeroLine35))
  (@Verified.join (Dots.closed ∘ signed) 36 2 2
  (@Verified.join (Dots.closed ∘ signed) 36 1 1
  all_zeroLine36
  all_zeroLine37)
  (@Verified.join (Dots.closed ∘ signed) 38 1 1
  all_zeroLine38
  all_zeroLine39)))

end XY.Square.Layers.Both.Atlas.Start
