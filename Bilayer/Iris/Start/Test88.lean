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

theorem all_zeroLine88 : Verified (Dots.closed ∘ signed) 88 1 := scanned (by decide +kernel)

theorem all_zeroLine89 : Verified (Dots.closed ∘ signed) 89 1 := scanned (by decide +kernel)

theorem all_zeroLine90 : Verified (Dots.closed ∘ signed) 90 1 := scanned (by decide +kernel)

theorem all_zeroLine91 : Verified (Dots.closed ∘ signed) 91 1 := scanned (by decide +kernel)

theorem all_zeroLine92 : Verified (Dots.closed ∘ signed) 92 1 := scanned (by decide +kernel)

theorem all_zeroLine93 : Verified (Dots.closed ∘ signed) 93 1 := scanned (by decide +kernel)

theorem all_zeroLine94 : Verified (Dots.closed ∘ signed) 94 1 := scanned (by decide +kernel)

theorem all_zeroLine95 : Verified (Dots.closed ∘ signed) 95 1 := scanned (by decide +kernel)

theorem all_zeroBlock88 : Verified (Dots.closed ∘ signed) 88 8 :=
  (@Verified.join (Dots.closed ∘ signed) 88 4 4
  (@Verified.join (Dots.closed ∘ signed) 88 2 2
  (@Verified.join (Dots.closed ∘ signed) 88 1 1
  all_zeroLine88
  all_zeroLine89)
  (@Verified.join (Dots.closed ∘ signed) 90 1 1
  all_zeroLine90
  all_zeroLine91))
  (@Verified.join (Dots.closed ∘ signed) 92 2 2
  (@Verified.join (Dots.closed ∘ signed) 92 1 1
  all_zeroLine92
  all_zeroLine93)
  (@Verified.join (Dots.closed ∘ signed) 94 1 1
  all_zeroLine94
  all_zeroLine95)))

end XY.Square.Layers.Both.Atlas.Start
