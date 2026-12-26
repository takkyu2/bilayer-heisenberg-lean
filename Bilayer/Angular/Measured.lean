module

public import Bilayer.Angular.Frame
public import Bilayer.Dynamic.Radial

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Angular
open Translation Response Bilayer.Order Bilayer.Dynamic

open Ward hiding wave kernel amplitude
open scoped BigOperators

variable {n m : ℕ} {g : ℝ} {u : Wave (box n g)}

/-! # Angular moments in position space -/

theorem diagonal_measured (u : Wave (box n g)) (k m : ℕ) (b : Bool) :
    (𝔼 p, cross p.1 * symbol m b p * spectrum u p k) =
      (if b then -radial (around u k) m (step b) else radial (around u k) m (step b)) := by
  rw [expect_eq_sum_div_card,card_univ,peel_flip _ _ (by
    intro p
    have h : cross (flipM p).1 = cross p.1 := mul_comm _ _
    simp [symbol,h])]
  have eq : around u k = fun y => (∑ f, Dynamic.central u k (orient f y)) / Fintype.card (Pose n) :=
    funext (around_mean u k)
  have hr : radial (around u k) m (step b) =
      (∑ p : Mode n, (4*zeta p)^m * (8*cross p.1 * Dynamic.offset u k p ((0:Cell),b))) /
        Fintype.card (Pose n) := by
    rw [eq,radial_div,radial_sum (fun f y => Dynamic.central u k (orient f y))]
    simp only [radial_frame,radial_central]
    rw [sum_comm]
    simp only [← mul_sum,offset_tiles]
  rw [hr]
  have hv : Fintype.card (Pose n) = 8 * Fintype.card (Mode n) := by
    simp [Pose,Frame,Fintype.card_prod]
  have ho (p : Mode n) : Dynamic.offset u k p ((0:Cell),b) =
      (if b then -parityM p else 1) * densityAt u p k := by
    cases b
    · simpa only [home,one_mul,Bool.false_eq_true,ite_false] using offset_home u k p
    simpa only [vertical,ite_true] using offset_vertical u k p
  simp only [hv,ho,symbol,Nat.cast_mul,Nat.cast_ofNat]
  have hcard : (0:ℝ) < Fintype.card (Mode n) := by positivity
  cases b <;> simp only [ite_true,Bool.false_eq_true,ite_false,← neg_div,← sum_neg_distrib]
  all_goals
    field_simp
    simp only [sum_mul]
    refine sum_congr rfl fun p _ => ?_
    ring

end Bilayer.Angular
