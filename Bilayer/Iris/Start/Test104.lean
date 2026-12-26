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

theorem all_zeroLine104 : Verified (Dots.closed ∘ signed) 104 1 := scanned (by decide +kernel)

theorem all_zeroLine105 : Verified (Dots.closed ∘ signed) 105 1 := scanned (by decide +kernel)

theorem all_zeroLine106 : Verified (Dots.closed ∘ signed) 106 1 := scanned (by decide +kernel)

theorem all_zeroLine107 : Verified (Dots.closed ∘ signed) 107 1 := scanned (by decide +kernel)

theorem all_zeroLine108 : Verified (Dots.closed ∘ signed) 108 1 := scanned (by decide +kernel)

theorem all_zeroLine109 : Verified (Dots.closed ∘ signed) 109 1 := scanned (by decide +kernel)

theorem all_zeroLine110 : Verified (Dots.closed ∘ signed) 110 1 := scanned (by decide +kernel)

theorem all_zeroLine111 : Verified (Dots.closed ∘ signed) 111 1 := scanned (by decide +kernel)

theorem all_zeroBlock104 : Verified (Dots.closed ∘ signed) 104 8 :=
  (@Verified.join (Dots.closed ∘ signed) 104 4 4
  (@Verified.join (Dots.closed ∘ signed) 104 2 2
  (@Verified.join (Dots.closed ∘ signed) 104 1 1
  all_zeroLine104
  all_zeroLine105)
  (@Verified.join (Dots.closed ∘ signed) 106 1 1
  all_zeroLine106
  all_zeroLine107))
  (@Verified.join (Dots.closed ∘ signed) 108 2 2
  (@Verified.join (Dots.closed ∘ signed) 108 1 1
  all_zeroLine108
  all_zeroLine109)
  (@Verified.join (Dots.closed ∘ signed) 110 1 1
  all_zeroLine110
  all_zeroLine111)))

end XY.Square.Layers.Both.Atlas.Start
