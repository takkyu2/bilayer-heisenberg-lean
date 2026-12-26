module

public import Bilayer.Weak.Pair

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Weak
open Translation Response Bilayer.Order Bilayer.Isolated

variable {n : ℕ} {g : ℝ} {P : Period} {v : Wave (plane n)} {u : Wave (box n g)}
  {F : Finset Cell} {a m : ℝ}

attribute [-instance] XY.configFintype

open Bilayer.Resolution

/-! # Exact relative factors of the two layer modes -/

theorem interchange {α : Type} [Fintype α] (F : Finset Cell) (f : Cell → Cell → α → ℝ) :
    (∑ x ∈ F, ∑ y ∈ F, ∑ z, f x y z) = ∑ z, ∑ x ∈ F, ∑ y ∈ F, f x y z := by
  rw [sum_comm (s:=univ)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem power_sum (F : Finset Cell) (u : Wave (box n g))
    (f : Config (box n g) → Rung n → ℝ) :
    (∑ x ∈ F, ∑ y ∈ F, ∑ r, power u f (r + wrap n x) (r + wrap n y)) =
      ∑ σ, ‖u σ‖^2 * ∑ r, (Resolution.move F (f σ) r)^2 := by
  rw [interchange]
  conv_rhs =>
    simp only [mul_sum]
    rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  simp only [power]
  rw [interchange]
  exact sum_congr rfl fun σ _ => by
    rw [sq (Resolution.move F (f σ) r),Resolution.move,sum_mul_sum]
    simp only [mul_sum]

theorem layered_identity (hg : 0 ≤ g) (hu : Ground (box n g) u) (F : Finset Cell) :
    layered F u = 6 * (Fintype.card (Rung n):ℝ) * (Q F (box n g) u + symmetric F u) := by
  erw [layer_eq]
  have h (x y : Cell) (r : Rung n) := plane_pair hg hu r x y
  simp only [h,← mul_sum,sum_add_distrib]
  rw [power_sum,power_sum,move_sum hg hu,together_sum hg hu]
  unfold Q window symmetric
  ring

theorem windows_lower (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hm : 0 ≤ m) (hv : Ground (plane n) v) (he : ∀ w, estimate F a m v w) :
    2*a - m*g ≤ 6 * (Q F (box n g) u + symmetric F u) := by
  have h := layered_lower hg hu hm hv he
  rw [layered_identity hg hu,mul_comm 6,mul_assoc] at h
  exact le_of_mul_le_mul_left h (by positivity)

theorem signed_windows {r : ℝ} (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hm : 0 ≤ m) (hv : Ground (plane n) v) (he : ∀ w, signedEstimate r F a m v w) :
    2*a - m*g ≤ 6*r * (Q F (box n g) u + symmetric F u) := by
  have h := signed_layered hg hu hm hv he
  rw [layered_identity hg hu] at h
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (Rung n):ℝ) by positivity)
  linarith

end Bilayer.Weak
