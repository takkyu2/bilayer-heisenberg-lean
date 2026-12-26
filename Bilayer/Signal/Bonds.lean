module

public import Bilayer.Signal.Bound
public import Bilayer.Order.Moments

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Signal
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Reading the two nearest-neighbour correlations out of the label table -/

variable {u : Wave (box n g)} (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
include hn hg hu

theorem obs_rung : obs u 3 = -12 * rungC u := by
  have h := Lin.row_val hn hg hu (k:=0) (.inl rfl) (m:=0) (by decide) true
  rw [Lin.table001,Lin.r001,Lin.val_cons,Lin.val_nil,expect_eq_sum_div_card,card_univ] at h
  simp only [symbol,pow_zero,one_mul,ite_true,spectrum_zero,first_rung] at h
  change obs u 3 * (1:ℝ) * ((-8:ℤ):ℝ) + 0 =
    96 * (vol (box n g) * rungC u / vol (box n g)) at h
  rw [mul_div_cancel_left₀ _ (vol_pos _).ne'] at h
  push_cast at h
  linarith

theorem obs_plane : obs u 27 = -12 * planeC u := by
  have e : (∑ p, 4*zeta p * structureF u p) = vol (box n g) * (4 * planeC u) := by
    have h := first u
    simp only [yVal,add_mul,sum_add_distrib] at h
    linarith [first_rung u]
  have h := Lin.row_val hn hg hu (k:=0) (.inl rfl) (m:=1) (by decide) false
  rw [Lin.table010,Lin.r010,Lin.val_cons,Lin.val_nil,expect_eq_sum_div_card,card_univ] at h
  simp only [symbol,pow_zero,pow_one,Bool.false_eq_true,ite_false,mul_one,spectrum_zero,e] at h
  change obs u 27 * ((-32:ℤ):ℝ) + 0 =
    96 * (vol (box n g) * (4 * planeC u) / vol (box n g)) at h
  rw [mul_div_cancel_left₀ _ (vol_pos _).ne'] at h
  push_cast at h
  linarith

end Bilayer.Signal
