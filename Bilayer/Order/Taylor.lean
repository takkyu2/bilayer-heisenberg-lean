module

public import Bilayer.Order.Series
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation

variable {n : ℕ} {g : ℝ}


/-! # Polynomial control away from the singular mode -/

def truncP (m : ℕ) (z : ℝ) := ∑ j ∈ range (m+1), central j * z^j
def remaining (m : ℕ) (z : ℝ) := 1 - Real.sqrt (1-z) * truncP m z
def slopeP (m : ℕ) (z : ℝ) :=
  (2*(m:ℝ)+1) * central m * z^m / (2 * Real.sqrt (1-z))

@[simp] theorem truncP_zero (z : ℝ) : truncP 0 z = 1 := by simp [truncP]

theorem truncP_add (m : ℕ) (z : ℝ) :
    truncP (m+1) z = truncP m z + central (m+1)*z^(m+1) := sum_range_succ ..

@[simp] theorem truncP_at_zero (m : ℕ) : truncP m 0 = 1 := by
  induction m with
  | zero => simp
  | succ j h => simp [truncP_add,h]

@[simp] theorem remaining_zero (m : ℕ) : remaining m 0 = 0 := by simp [remaining]

theorem truncP_nonneg (m : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ truncP m z :=
  sum_nonneg fun _ _ => mul_nonneg (central_pos _).le (pow_nonneg hz _)

theorem remaining_cont (m : ℕ) : Continuous (remaining m) := by
  unfold remaining truncP
  fun_prop

theorem remaining_deriv (m : ℕ) (z : ℝ) (hz : z < 1) :
    HasDerivAt (remaining m) (slopeP m z) z := by
  have hp := sub_pos.mpr hz
  have hq := Real.sqrt_pos.mpr hp
  have hh : HasDerivAt (fun x : ℝ => Real.sqrt (1-x)) (-1 / (2 * Real.sqrt (1-z))) z :=
    ((hasDerivAt_id' z).const_sub _).sqrt hp.ne'
  induction m with
  | zero =>
    rw [show remaining 0 = fun x => 1 - Real.sqrt (1-x) by funext x; simp [remaining]]
    convert hh.const_sub 1 using 1
    simp only [slopeP,Nat.cast_zero,central_zero,pow_zero]
    ring
  | succ m ih =>
    have he : remaining (m+1) = fun x =>
        remaining m x - Real.sqrt (1-x) * (central (m+1) * x^(m+1)) := by
      funext x
      rw [remaining,truncP_add,remaining]
      ring
    rw [he]
    convert ih.sub (hh.mul ((hasDerivAt_pow (m+1) z).const_mul (central (m+1)))) using 1
    dsimp only [slopeP]
    rw [Nat.add_sub_cancel,pow_succ]
    push_cast
    field_simp
    linear_combination z^m * central_rec m + 2*((m:ℝ)+1) * central (m+1) * z^m *
      Real.sq_sqrt hp.le

theorem truncP_negative (m : ℕ) {z : ℝ} (hz : z ≤ 0) :
    (Real.sqrt (1-z))⁻¹ ≤ truncP (2*m) z := by
  rcases hz.eq_or_lt with rfl|hl
  · simp
  have hp := Real.sqrt_pos.mpr (show 0 < 1-z by linarith)
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope _ _ hl (remaining_cont (2*m)).continuousOn
    (fun x h => remaining_deriv _ x (by linarith [h.2]))
  have hn : 0 ≤ slopeP (2*m) c := by
    rw [slopeP,pow_mul]
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (central_pos _).le)
      (pow_nonneg (sq_nonneg _) _)) (by positivity)
  rw [remaining_zero,remaining] at he
  rw [he,le_div_iff₀ (by linarith : 0 < 0-z)] at hn
  rw [inv_le_iff_one_le_mul₀ hp]
  linarith


def remBd (m : ℕ) (r : ℝ) :=
  (2*(m:ℝ)+1)*r^m / (2*(1-r))

theorem remBd_tendsto {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Tendsto (fun m => remBd (2*m) r) atTop (𝓝 0) := by
  have h₁ := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hr hr').const_mul (2:ℝ)
  have h₂ := (h₁.add (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr')).div_const (2*(1-r))
  have h₃ : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun m => show m ≤ 2*m by omega) tendsto_id
  simpa only [Function.comp_def,pow_one,zero_add,mul_zero,add_zero,zero_div,remBd,add_mul,
    one_mul,mul_assoc] using h₂.comp h₃

theorem truncP_le (m : ℕ) {r z : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hz : z ≤ r) :
    (Real.sqrt (1-z))⁻¹ ≤ truncP (2*m) z + remBd (2*m) r := by
  have hp := sub_pos.mpr hr'
  have hq := Real.sqrt_pos.mpr hp
  have hs := Real.sqrt_le_sqrt (sub_le_sub_left hz 1)
  have hh : 0 ≤ remBd (2*m) r := by unfold remBd; positivity
  rcases le_or_gt z 0 with hn|hn
  · exact (truncP_negative m hn).trans (le_add_of_nonneg_right hh)
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope _ _ hn (remaining_cont (2*m)).continuousOn
    (fun x h => remaining_deriv _ x (h.2.trans (hz.trans_lt hr')))
  let w : ℝ := (2*((2*m:ℕ):ℝ)+1)*r^(2*m) / (2 * Real.sqrt (1-r))
  have hw : 0 ≤ w := by unfold w; positivity
  have hc' : c ≤ r := hc.2.le.trans hz
  have hn' : 0 ≤ c := hc.1.le
  have hd : slopeP (2*m) c ≤ w := by
    unfold slopeP w
    nth_rw 1 [show (2*((2*m:ℕ):ℝ)+1)*r^(2*m) = (2*((2*m:ℕ):ℝ)+1)*1*r^(2*m) by ring]
    have ha := central_pos (2*m)
    gcongr
    exact central_le_one _
  rw [he,remaining_zero,sub_zero,sub_zero,div_le_iff₀ hn] at hd
  have ht : remaining (2*m) z ≤ remBd (2*m) r * Real.sqrt (1-z) := by
    apply le_trans (hd.trans (mul_le_of_le_one_right hw (hz.trans hr'.le)))
    apply le_trans _ (mul_le_mul_of_nonneg_left hs hh)
    apply le_of_eq
    unfold remBd w
    field_simp
    rw [Real.sq_sqrt hp.le]
  rw [inv_le_iff_one_le_mul₀ (hq.trans_le hs)]
  unfold remaining at ht
  linarith


theorem truncP_grid {m : ℕ} (hm : 2*m < side n) :
    ∑ k : Rung n, truncP (2*m) (gamma k) = grid n * initialSum (m+1) := by
  induction m with
  | zero => simp [grid,initialSum]
  | succ m ih =>
    have hh : initialSum (m+1+1) = initialSum (m+1) + term (m+1) := sum_range_succ ..
    simp only [Nat.mul_succ,truncP_add (2*m+1),truncP_add (2*m),sum_add_distrib,← mul_sum]
    rw [ih (by omega),sum_walk (m:=2*m+1) (by omega),walk_odd,
      sum_walk (m:=2*m+1+1) (by omega),show 2*m+1+1 = 2*(m+1) by omega,walk_even,hh]
    unfold term
    ring

end Bilayer.Order
