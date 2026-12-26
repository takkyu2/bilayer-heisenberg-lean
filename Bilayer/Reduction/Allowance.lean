module

public import Bilayer.Reduction.Rung
public import XXZ.DotsEquations

/-! A finite bound for the rung error of each antisymmetric column. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Dots (Fit)

set_option maxHeartbeats 800000
variable {w : World} {n : ℕ}
variable {B : Dots.Tile}

theorem rung_total (ha : (part w B .z)ᴴ = -part w B .z) :
    |∑ r, rung w B r| ≤ B.2.length * (2 * (width B:ℝ)) := by
  let l := B.2.map (Bilayer.wrap w.L)
  have ht : ∑ r, rung w B r = ∑ r ∈ l.toFinset, rung w B r := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro r _ hr
    have hh (b) (x) (hx : x ∈ B.2) : ((r,b) : Vertex w.L) ≠ point w x := by
      intro h
      exact hr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,(congrArg Prod.fst h).symm⟩))
    exact outside (by simp) (hh false) (hh true) ha
  rw [ht]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (sum_le_sum (g:=fun _ => 2 * (width B:ℝ))
    (fun r _ => field_bound (i:=(r,false)) (j:=(r,true)) ha (by simp)))
  rw [sum_const,nsmul_eq_mul]
  have hl : l.toFinset.card ≤ B.2.length := l.toFinset_card_le.trans (by simp [l])
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)

def chargeValue (e : Dots.Equation) (w : World) :=
  if Dots.focus (Dots.tile e.center) (e.terms.map Dots.Contact.edge) then
    (e.scale:ℝ) * Dots.total (e.terms.map Dots.Contact.edge)
      (fun a => full w (Dots.fromEdge a) (Dots.tile e.center))
  else 0

def allowance (e : Dots.Equation) : ℕ :=
  e.scale.natAbs * (Dots.tile e.center).2.length * (2 * width (Dots.tile e.center))

theorem charge_bound (e : Dots.Equation) :
    ∀ᶠ w in large, |chargeValue e w| ≤ (allowance e:ℝ) * w.g := by
  by_cases h : Dots.focus (Dots.tile e.center) (e.terms.map Dots.Contact.edge) = true
  · have h' := h
    simp only [Dots.focus,Bool.and_eq_true,decide_eq_true_eq] at h'
    have hf := Dots.valid_tile h'.1.1.1
    filter_upwards [column_sum hf h'.1.1.2 h'.1.2 h'.2,part_adjoint hf .z] with w hw ha
    rw [ite_eq_left h'.1.1.2] at ha
    rw [chargeValue,ite_eq_left h,eq_neg_of_add_eq_zero_left hw,abs_mul,abs_neg,abs_mul,
      abs_of_nonneg w.nonneg]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (rung_total ha) w.nonneg) (abs_nonneg _))
    rw [allowance]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact le_of_eq (by ring)
  exact Eventually.of_forall fun w => by
    rw [chargeValue,ite_eq_right h,abs_zero]
    exact mul_nonneg (by positivity) w.nonneg

end XY.Square.Layers
