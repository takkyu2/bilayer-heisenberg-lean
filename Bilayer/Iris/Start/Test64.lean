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

theorem all_zeroLine64 : Verified (Dots.closed ∘ signed) 64 1 := scanned (by decide +kernel)

theorem all_zeroLine65 : Verified (Dots.closed ∘ signed) 65 1 := scanned (by decide +kernel)

theorem all_zeroLine66 : Verified (Dots.closed ∘ signed) 66 1 := scanned (by decide +kernel)

theorem all_zeroLine67 : Verified (Dots.closed ∘ signed) 67 1 := scanned (by decide +kernel)

theorem all_zeroLine68 : Verified (Dots.closed ∘ signed) 68 1 := scanned (by decide +kernel)

theorem all_zeroLine69 : Verified (Dots.closed ∘ signed) 69 1 := scanned (by decide +kernel)

theorem all_zeroLine70 : Verified (Dots.closed ∘ signed) 70 1 := scanned (by decide +kernel)

theorem all_zeroLine71 : Verified (Dots.closed ∘ signed) 71 1 := scanned (by decide +kernel)

theorem all_zeroBlock64 : Verified (Dots.closed ∘ signed) 64 8 :=
  (@Verified.join (Dots.closed ∘ signed) 64 4 4
  (@Verified.join (Dots.closed ∘ signed) 64 2 2
  (@Verified.join (Dots.closed ∘ signed) 64 1 1
  all_zeroLine64
  all_zeroLine65)
  (@Verified.join (Dots.closed ∘ signed) 66 1 1
  all_zeroLine66
  all_zeroLine67))
  (@Verified.join (Dots.closed ∘ signed) 68 2 2
  (@Verified.join (Dots.closed ∘ signed) 68 1 1
  all_zeroLine68
  all_zeroLine69)
  (@Verified.join (Dots.closed ∘ signed) 70 1 1
  all_zeroLine70
  all_zeroLine71)))

end XY.Square.Layers.Both.Atlas.Start
