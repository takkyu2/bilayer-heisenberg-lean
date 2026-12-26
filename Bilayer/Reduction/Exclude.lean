module

public import Bilayer.Reduction.SplitPlane
public import Bilayer.Reduction.Score

/-! The inactive sheet commutes with every planar column. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Dots (Dye)
open Bilayer.Pole (operator)
open Bilayer (Rung lattice)
namespace Sheet

set_option maxHeartbeats 800000
variable {w : World} {n : ℕ}


def Below (A : Op (Vertex n)) : Prop :=
  ∀ r : Rung n, ∀ a : Dye, Commute (spin (upper r) a) A

theorem opposite (r t : Rung n) : upper r ≠ lower t := by
  intro e
  have h : r = t := congrArg Prod.fst e
  subst t
  have hh : (!Bilayer.shade r) = Bilayer.shade r := congrArg Prod.snd e
  cases Bilayer.shade r <;> simp_all

theorem far_pair (r : Rung n) (a : Dye) :
    Commute (spin (upper r) a) (planeSum n) := by
  apply Commute.sum_right
  intro e _
  have h (t : Rung n) (b : Dye) := separate (opposite r t) a b
  exact (((h _ _).mul_right (h _ _)).add_right ((h _ _).mul_right (h _ _))).add_right
    ((h _ _).mul_right (h _ _))

theorem wave_below (w : World) (p : Cell) (a : Dye) (k : ℕ) :
    Below (wave w p a k) := by
  induction k with
  | zero =>
    intro r b
    rw [wave]
    exact (separate (above_left r p) b a).smul_right _
  | succ k ih =>
    intro r b
    rw [wave,deriv,adOp]
    have h := far_pair r b
    exact ((h.mul_right (ih r b)).sub_right ((ih r b).mul_right h)).smul_right _

theorem inactive {A : Op (Vertex n)} (ha : Below A) (r t : Rung n)
    (h : (upper r).2 ≠ (upper t).2) :
    adOp (Bilayer.Pole.joint (upper r) (upper t)) A = 0 := by
  have hq : Commute (pair (upper r) (upper t)) A :=
    (((ha r _).mul_left (ha t _)).add_left ((ha r _).mul_left (ha t _))).add_left
      ((ha r _).mul_left (ha t _))
  rw [pair_joint h,smul_ad,sub_ad,adOp,hq.eq,adOp,one_mul,mul_one,sub_self,sub_self,
    sub_zero,smul_zero]

theorem exclude {A : Op (Vertex w.L)} (hn : 0 < w.L) (ha : Below A) :
    adOp (operator w.L 0) A = (2:ℂ)⁻¹ • deriv w A := by
  rw [split_zero hn,sum_ad,deriv_sum,Finset.smul_sum]
  apply sum_congr rfl
  rintro ⟨r,d⟩ _
  have hc : (lower r).2 ≠ (lower (r+lattice w.L d)).2 := by
    simp only [lower,Bilayer.change_shade (Bilayer.tone_lattice _ _)]
    cases Bilayer.shade r <;> decide
  have hu : (upper r).2 ≠ (upper (r+lattice w.L d)).2 := by
    simp only [upper,Bilayer.change_shade (Bilayer.tone_lattice _ _)]
    cases Bilayer.shade r <;> decide
  rw [planes,linear_ad,inactive ha _ _ hu,add_zero,pair_joint hc,smul_ad,sub_ad,
    show adOp 1 A = 0 by simp [adOp],sub_zero,partialOp,smul_smul]
  rw [show (1:ℂ)/4 = 2⁻¹*2⁻¹ by norm_num]
  rfl

end Sheet
end XY.Square.Layers
