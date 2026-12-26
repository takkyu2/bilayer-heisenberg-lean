module

public import Bilayer.Reduction.Sparse
public import XXZ.TraceKey

/-! TraceKey on layer zero. The input and all finite combinatorial tests are shared. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Instrument Pulse.Axis Momentum Bands
namespace Sheet

set_option maxHeartbeats 800000
variable {w : World} {n m : ℕ}

variable {p : ℕ → Cell} {α : Type}

theorem key_reduce (hp : Function.Injective p) (a : Dots.Product) :
    ∀ᶠ w in large, unitOp w p a = ((Bands.Spins.key a).2:ℂ) • unitOp w p (Bands.Spins.key a).1 := by
  filter_upwards [normalize hp a.2] with w hw
  simp only [Bands.Spins.key,unitOp,Nat.add_eq,hw,smul_smul,← pow_add]
  rw [Bands.Spins.unit_reduce]

theorem lin_combine [BEq α] [LawfulBEq α] (l : Dots.Lin α) (a : α × ℤ) (f : α → Op (Vertex w.L)) :
    Dots.lin (Dots.combine a l) f = (a.2:ℂ) • f a.1 + Dots.lin l f := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [Dots.combine,cond_eq_ite,beq_iff_eq]
    split
    · rename_i h
      simp only [Dots.lin,Dots.total_cons,h,Int.cast_add,add_smul,add_assoc]
    · simp only [Dots.lin,Dots.total_cons] at ih ⊢; rw [ih,add_left_comm]

theorem terms_eq (hp : Function.Injective p) (k : ℤ) (u l) :
    ∀ᶠ w in large, Dots.lin (Bands.Spins.addTerms k u l) (unitOp w p) =
      (k:ℂ) • evaluate w p u + Dots.lin l (unitOp w p) := by
  induction u with
  | nil => simp [Bands.Spins.addTerms,evaluate]
  | cons a u ih =>
    filter_upwards [ih,key_reduce hp a] with w hw h'
    rw [Bands.Spins.addTerms,lin_combine (w:=w),hw,evaluate,evaluate,Dots.total_cons,h',smul_add,smul_smul,
      Int.cast_mul,add_assoc]

theorem contract_eq (hp : Function.Injective p) (l) :
    ∀ᶠ w in large, Dots.lin (Bands.Spins.contract l) (unitOp w p) = Dots.lin l (evaluate w p) := by
  induction l with
  | nil => simp [Bands.Spins.contract,Dots.lin]
  | cons a l ih =>
    filter_upwards [ih,terms_eq hp a.2 a.1 (Bands.Spins.contract l)] with w hw h'
    rw [Bands.Spins.contract,h',hw]
    rfl

theorem zero_test {l} (hv : Bands.Spins.vanishes l) (hp : Function.Injective p) :
    ∀ᶠ w in large, Dots.lin l (evaluate w p) = 0 := by
  filter_upwards [contract_eq hp l] with w hw
  rw [← hw]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  rw [eq_of_beq (List.all_eq_true.mp hv _ ha),Int.cast_zero,zero_smul]

end Sheet
end XY.Square.Layers
