module

public import Bilayer.Remesh.Rim

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open XY.Square.Bands XY.Square.Bands.Ledger

namespace Bilayer.Remesh

variable {x y u v d : ℝ} {n m : ℕ} {w : Law} {M : Moments}

theorem odd_interp (M : Moments) (d : ℝ) (k : ℕ) (H : XY.Cell → ℝ) :
    oddRow (interpolated d M) k H = (1-d)*oddRow M k H + d*oddRow anchor k H := by
  simp only [oddRow,LinearMap.coe_mk,AddHom.coe_mk,interpolated,mul_add,
    sum_add_distrib,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

theorem bill_interp (v : Ledger.Note) (M : Moments) (d : ℝ) :
    finalBill v (interpolated d M) 1 = (1-d)*finalBill v M 1 + d*finalBill v anchor 1 := by
  simp only [finalBill,value,oddTerms,odd_interp]
  ring

def radius : Moments := fun k _ => cost k * cost 0

theorem eligible_box (hM : Eligible M) : M ∈ Set.Icc (-radius) radius := by
  exact ⟨fun k z => (abs_le.mp (hM z k 0)).1,fun k z => (abs_le.mp (hM z k 0)).2⟩

theorem bill_abs (v : Ledger.Note) : ∃ B : ℝ, 0 ≤ B ∧ ∀ M, Eligible M → |finalBill v M 1| ≤ B := by
  have h : Continuous (fun A : Moments => |finalBill v A 1|) := by
    simp only [finalBill,value,oddTerms,oddRow,LinearMap.coe_mk,AddHom.coe_mk]
    fun_prop
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a:=-radius) (b:=radius)).image h).bddAbove
  exact ⟨max B 0,le_max_right _ _,fun M hM =>
    le_trans (hB ⟨M,eligible_box hM,rfl⟩) (le_max_left _ _)⟩

end Bilayer.Remesh
