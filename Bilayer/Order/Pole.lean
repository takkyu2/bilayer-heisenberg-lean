module

public import Bilayer.Order.Radius
public import Bilayer.Order.Taylor

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation

variable {n : ℕ} {g : ℝ}


/-! # An eventually uniform grid estimate, with the zero mode excluded

Lean's total inverse makes the value of pole at 1 equal to zero.
The truncation degree is chosen before taking the thermodynamic limit. -/

theorem pole_local {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/2) (m : ℕ) (k : Rung n) :
    pole (gamma k) ≤ truncP (2*m) (gamma k) + remBd (2*m) (1-(2*δ)^2) +
      if radius k ≤ ⌊δ * side n⌋₊ then pole (gamma k) else 0 := by
  have hr : 0 ≤ 1-(2*δ)^2 := by nlinarith
  have hr' : 1-(2*δ)^2 < 1 := by nlinarith
  by_cases hk : gamma k ≤ 1-(2*δ)^2
  · exact (truncP_le m hr hr' hk).trans (le_add_of_nonneg_right (by
      split; exact pole_nonneg _; exact le_rfl))
  have h : radius k ≤ ⌊δ * side n⌋₊ := by
    apply Nat.le_floor
    by_contra! hp
    have hs : 0 < (side n:ℝ) := by unfold side; positivity
    have hb : 2*δ < 2*(radius k:ℝ)/side n := by
      rw [lt_div_iff₀ hs]; linarith
    exact hk ((edge_radius k).trans (sub_le_sub_left
      (pow_le_pow_left₀ (by positivity) hb.le 2) _))
  rw [ite_eq_left h]
  exact le_add_of_nonneg_left (add_nonneg (truncP_nonneg _ (hr.trans (le_of_not_ge hk)))
    (by unfold remBd; positivity))

theorem pole_split {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/2)
    {m : ℕ} (hm : 2*m < side n) :
    (∑ k : Rung n, pole (gamma k)) ≤
      grid n * (initialSum (m+1) + remBd (2*m) (1-(2*δ)^2) + 8*δ) := by
  apply (sum_le_sum (s:=univ) fun k _ => pole_local hd hd' m k).trans
  rw [sum_add_distrib,sum_add_distrib,truncP_grid hm,sum_const,card_univ,nsmul_eq_mul,
    ← sum_filter,mul_add,mul_add]
  apply add_le_add (le_of_eq rfl)
  apply (disk_bound n _).trans
  rw [grid_eq]
  have h := Nat.floor_le (show 0 ≤ δ * side n by positivity)
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 8*(side n:ℝ))).trans_eq (by ring)

theorem large_side (m : ℕ) : ∀ᶠ n : ℕ in atTop, m < side n := by
  filter_upwards [eventually_ge_atTop m] with n hn
  unfold side; omega

theorem pole_sum : ∀ᶠ n : ℕ in atTop,
    (∑ k : Rung n, pole (gamma k)) ≤ grid n * (1285765/1000000) := by
  let δ : ℝ := 1/100000000
  have h := remBd_tendsto (r:=1-(2*δ)^2) (by norm_num [δ]) (by norm_num [δ])
  obtain ⟨m,hm⟩ := (h.eventually (gt_mem_nhds (show (0:ℝ) < 1/10000000 by norm_num))).exists
  filter_upwards [large_side (2*m)] with n hn
  apply (pole_split (δ:=δ) (by norm_num [δ]) (by norm_num [δ]) hn).trans
  apply mul_le_mul_of_nonneg_left _ (grid_pos _).le
  change remBd (2*m) (1-(2*δ)^2) < 1/10000000 at hm
  unfold δ at *
  linarith [partial_bound (m+1)]

end Bilayer.Order
