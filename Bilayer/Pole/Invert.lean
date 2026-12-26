module

public import Bilayer.Pole.Orbit

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix BigOperators

namespace Bilayer.Pole
open Translation Response RP Bilayer.Order Bilayer.Dynamic

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
set_option maxHeartbeats 700000

theorem offset_orbit (p : Mode n) (x : Addr) :
    (∑ f : Frame, Dynamic.offset u k p (orient f x)) = 8 * orbit x p * densityAt u p k := by
  rw [Dynamic.fourier,sum_comm (s:= (univ : Finset (Mode n)))]
  simp only [Dynamic.offset,← sum_div,← mul_div_assoc,mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum,orbit_kernel,mul_left_comm]

/-- Reconstruction for an arbitrary displacement and either relative sublattice.
The expectation includes the two layer modes. -/
theorem orbit_mean (u : Wave (box n g)) (k : ℕ) (x : Addr) :
    (𝔼 p, orbit x p * spectrum u p k) = around u k x := by
  rw [expect_eq_sum_div_card,card_univ,peel_flip _ _ (orbit_flip x),around_mean]
  have hv : Fintype.card (Pose n) = 8 * Fintype.card (Mode n) := by
    simp [Pose,Frame,Fintype.card_prod]
  simp only [← offset_sum u k,hv,Nat.cast_mul,Nat.cast_ofNat]
  rw [sum_comm (s:= (univ : Finset Frame))]
  simp only [offset_orbit, mul_assoc, ← mul_sum]
  field_simp

end Bilayer.Pole
