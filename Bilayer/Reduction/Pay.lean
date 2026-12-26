module

public import Bilayer.Reduction.Lines
public import Bilayer.Reduction.Debit
public import Bilayer.Reduction.ScalarForm
public import Bilayer.Reduction.VectorForm
public import Bilayer.Reduction.StripForm
public import Bilayer.Reduction.WallForm
public import XXZ.Atlas.Credit

/-! An unconditional estimate for the same-sheet linear combination.
Each of the four Gram contributions is nonnegative. Only the skew columns
are charged for the rung part of the Hamiltonian. -/

@[expose] public section
noncomputable section
open Classical Filter Topology Finset

namespace XY.Square.Layers.Atlas.Lifted
open Dots.Atlas.Singlet
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
set_option Elab.async false

theorem revenue_bound :
    Covered codes pageCount revenue 94722456460463061716101496832 :=
  (earnsScalar.add earnsVector).add_covered
    (earnsWall.add_covered (earnsStrip.add_covered contacts))

def sheetPrice (w : World) :=
  ∑ k ∈ range pageCount, subtotal codes invoice w k (Dots.Atlas.span invoice k)

theorem sheet_gives :
    Gives codes pageCount (Dots.Atlas.spread invoice) sheetPrice :=
  Eventually.of_forall fun w =>
    ⟨_,fun k _ => wideLine_ok codes invoice w k (Dots.Atlas.span invoice k),rfl⟩

theorem credit_of {x : World → ℝ} (hx : Gives codes pageCount (Dots.Atlas.spread invoice) x) :
    ∀ᶠ w in large, (-108361959538876853329575542784:ℝ) +
      4*83103305103326772237642498048*target w - 6102002269771995455422464 -
      3*94722456460463061716101496832*w.g ≤ 16777216*x w := by
  have h := spatial_test (n:=pageCount) (D:=codes) (r:=remainder) (f:=fees) (t:=16777216) (c:=constantTerm) (e:=Dots.Atlas.Singlet.energy)
    (by decide +kernel) empty_code first_code hx revenue_bound all_costs Dots.Atlas.Singlet.balanced
  rw [total_cost] at h
  simp only [Dots.Atlas.Singlet.energy,constantTerm,Int.cast_neg,Int.cast_ofNat,Nat.cast_ofNat] at h
  exact h

theorem same_sheet_bound :
    ∀ᶠ w in large, (-108361959538876853329575542784:ℝ) +
      4*83103305103326772237642498048*target w - 6102002269771995455422464 -
      3*94722456460463061716101496832*w.g ≤ 16777216*sheetPrice w :=
  credit_of sheet_gives

end XY.Square.Layers.Atlas.Lifted
