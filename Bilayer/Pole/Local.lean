module

public import Bilayer.Pole.Rows

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix BigOperators

namespace Bilayer.Pole
open Translation Response RP Bilayer.Order Bilayer.Dynamic

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
set_option maxHeartbeats 700000


theorem one_as_labels (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (p : Mode n) :
    96 * spectrum u p 1 =
      -8 * ((4 + 4*zeta p)*obs u 27 + (1 + parityM p)*g*obs u 3) := by
  rw [spectrum_one (by unfold side at hn; omega) hg hu,Signal.obs_plane hn hg hu,
    Signal.obs_rung hn hg hu]
  ring

def projection (w : Mode n → ℝ) (x : Addr) : ℝ := 𝔼 p, w p * orbit x p

theorem project_odd (hu : Ground (box n g) u) (hk : Odd k) (hn : 2*k < side n)
    (w : Mode n → ℝ) (hw : ∀ p, w (mirrorX p) = w p) :
    (𝔼 p, w p * spectrum u p k) =
      ∑ x ∈ reachSet k, projection w x * around u k x := by
  simp only [projection,expect_eq_sum_div_card,orbit_odd hu hk hn w hw]
  simp only [oddSymbol,mul_sum,← mul_assoc]
  rw [sum_comm,sum_div]
  simp only [div_mul_eq_mul_div,sum_mul]

theorem project_three (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (w : Mode n → ℝ) (hw : ∀ p, w (mirrorX p) = w p) :
    96 * (𝔼 p, w p * spectrum u p 3) =
      ∑ x ∈ reachSet 3, projection w x * Lin.val u (Lin.localLin 3 x) := by
  rw [project_odd hu (by decide : Odd 3) (by omega) w hw,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have ha : Close 4 x := by
    have h := within hx
    simp only [Close,Pauli.Patch.Inside] at *
    omega
  rw [spot hn hg hu (k:=3) (x:=x) (.inr ⟨.inr rfl,ha⟩),mul_left_comm]

theorem project_one (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (w : Mode n → ℝ) :
    96 * (𝔼 p, w p * spectrum u p 1) =
      -8 * ((𝔼 p, w p * (4+4*zeta p))*obs u 27 +
        (𝔼 p, w p * (1+parityM p))*g*obs u 3) := by
  simp only [mul_expect,expect_mul,← expect_add_distrib]
  refine expect_congr rfl fun p _ => ?_
  linear_combination w p * one_as_labels hn hg hu p

end Bilayer.Pole
