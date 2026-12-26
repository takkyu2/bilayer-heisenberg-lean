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

theorem all_zeroLine40 : Verified (Dots.closed ∘ signed) 40 1 := scanned (by decide +kernel)

theorem all_zeroLine41 : Verified (Dots.closed ∘ signed) 41 1 := scanned (by decide +kernel)

theorem all_zeroLine42 : Verified (Dots.closed ∘ signed) 42 1 := scanned (by decide +kernel)

theorem all_zeroLine43 : Verified (Dots.closed ∘ signed) 43 1 := scanned (by decide +kernel)

theorem all_zeroLine44 : Verified (Dots.closed ∘ signed) 44 1 := scanned (by decide +kernel)

theorem all_zeroLine45 : Verified (Dots.closed ∘ signed) 45 1 := scanned (by decide +kernel)

theorem all_zeroLine46 : Verified (Dots.closed ∘ signed) 46 1 := scanned (by decide +kernel)

theorem all_zeroLine47 : Verified (Dots.closed ∘ signed) 47 1 := scanned (by decide +kernel)

theorem all_zeroBlock40 : Verified (Dots.closed ∘ signed) 40 8 :=
  (@Verified.join (Dots.closed ∘ signed) 40 4 4
  (@Verified.join (Dots.closed ∘ signed) 40 2 2
  (@Verified.join (Dots.closed ∘ signed) 40 1 1
  all_zeroLine40
  all_zeroLine41)
  (@Verified.join (Dots.closed ∘ signed) 42 1 1
  all_zeroLine42
  all_zeroLine43))
  (@Verified.join (Dots.closed ∘ signed) 44 2 2
  (@Verified.join (Dots.closed ∘ signed) 44 1 1
  all_zeroLine44
  all_zeroLine45)
  (@Verified.join (Dots.closed ∘ signed) 46 1 1
  all_zeroLine46
  all_zeroLine47)))

end XY.Square.Layers.Both.Atlas.Start
