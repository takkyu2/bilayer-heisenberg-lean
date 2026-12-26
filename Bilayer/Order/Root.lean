module

public import Bilayer.Order.Pole

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation

variable {n : ℕ} {g : ℝ}


/-! # Lower bound on the square-root average

This gives the integral of z times the singular majorant with the
appropriate direction of rounding. -/

theorem sqrt_lower (m : ℕ) {z : ℝ} (hz : z ≤ 1) :
    (1-z) * truncP (2*m+1) z ≤ Real.sqrt (1-z) := by
  have h : 0 ≤ remaining (2*m+1) z := by
    rcases lt_trichotomy z 0 with he|he|he
    · obtain ⟨c,hc,hd⟩ := exists_hasDerivAt_eq_slope _ _ he (remaining_cont (2*m+1)).continuousOn
        (fun x h => remaining_deriv _ x (by linarith [h.2]))
      have hs : slopeP (2*m+1) c ≤ 0 := by
        rw [slopeP,pow_succ,pow_mul]
        apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (central_pos _).le)
          (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sq_nonneg _) _) hc.2.le)
      rw [hd,remaining_zero,div_le_iff₀ (by linarith : 0 < 0-z)] at hs
      linarith
    · rw [he,remaining_zero]
    obtain ⟨c,hc,hd⟩ := exists_hasDerivAt_eq_slope _ _ he (remaining_cont (2*m+1)).continuousOn
      (fun x h => remaining_deriv _ x (h.2.trans_le hz))
    have hs : 0 ≤ slopeP (2*m+1) c := by
      have := hc.1
      have := central_pos (2*m+1)
      unfold slopeP
      positivity
    rwa [hd,remaining_zero,sub_zero,sub_zero,le_div_iff₀ he,zero_mul] at hs
  unfold remaining at h
  have he := mul_le_mul_of_nonneg_left (sub_nonneg.mp h) (Real.sqrt_nonneg (1-z))
  rwa [← mul_assoc,← sq,Real.sq_sqrt (sub_nonneg.mpr hz),mul_one] at he

def loss (x : ℝ) := (4*x+1)*(2*x+1)/(8*(x+1)^2)
def correction (x : ℝ) := 5/6 + (19/240)/(x + 1/2)
def rootSum (m : ℕ) := ∑ j ∈ range m, term j * (1-loss j)
def subsol (m : ℕ) := rootSum m + term m * correction m

theorem loss_eq (m : ℕ) :
    central (2*m+1) * central (m+1)^2 = term m * loss m := by
  have h (j : ℕ) : central (j+1) = (2*j+1) * central j / (2*((j:ℝ)+1)) := by
    rw [eq_div_iff (by positivity),mul_comm]; exact central_rec j
  rw [h,h m,term,loss]
  push_cast
  field_simp
  ring

theorem sub_step {x : ℝ} (hx : 2 ≤ x) :
    correction x ≤ 1-loss x + ratio x * correction (x+1) := by
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le hx
  unfold correction loss ratio
  field_simp
  ring_nf
  nlinarith

theorem sub_up {m : ℕ} (hm : 8 ≤ m) : subsol 8 ≤ subsol m := by
  induction m,hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine ih.trans ?_
    rw [subsol,subsol,rootSum,rootSum,sum_range_succ,term_step,Nat.cast_add,Nat.cast_one]
    have he : 2 ≤ (m:ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    linarith [mul_le_mul_of_nonneg_left (sub_step he) (term_pos m).le]

theorem sub_eight : 9580901/10000000 ≤ subsol 8 := by
  norm_num [subsol,rootSum,correction,loss,sum_range_succ,term_step,ratio]

theorem root_limit : ∃ m, 95809/100000 ≤ rootSum (m+1) := by
  have h := (summable_of_sum_range_le (fun n => (term_pos n).le) partial_bound).tendsto_atTop_zero
  obtain ⟨m,hm,hm'⟩ := ((eventually_ge_atTop 8).and
    (h.eventually (gt_mem_nhds (show (0:ℝ) < 1/10000000 by norm_num)))).exists
  have hc : correction m ≤ 1 := by
    unfold correction
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hh := sub_eight.trans (sub_up hm)
  rw [subsol] at hh
  change term m < 1/10000000 at hm'
  refine ⟨m-1,?_⟩
  rw [show m-1+1 = m by omega]
  linarith [mul_le_mul_of_nonneg_left hc (term_pos m).le]


theorem root_grid {m : ℕ} (hm : 2*(m+1) < side n) :
    (∑ k : Rung n, (1-gamma k) * truncP (2*m+1) (gamma k)) = grid n * rootSum (m+1) := by
  have hstep (j : ℕ) (hj : 2*(j+1) < side n) :
      (∑ k : Rung n, (1-gamma k) * (central (2*j)*gamma k^(2*j) +
        central (2*j+1)*gamma k^(2*j+1))) =
        grid n * (term j * (1-loss j)) := by
    have he (z : ℝ) : (1-z) * (central (2*j)*z^(2*j) + central (2*j+1)*z^(2*j+1)) =
        central (2*j)*z^(2*j) + (central (2*j+1) - central (2*j))*z^(2*j+1) -
        central (2*j+1)*z^(2*(j+1)) := by rw [Nat.mul_succ,pow_add,pow_succ]; ring
    simp only [he,sum_sub_distrib,sum_add_distrib,← mul_sum,
      sum_walk (m:=2*j) (by omega : 2*j < side n),sum_walk (m:=2*j+1) (by omega : 2*j+1 < side n),
      sum_walk hj,walk_even,walk_odd]
    rw [mul_left_comm (central (2*j+1)) (grid n),loss_eq]
    unfold term
    ring
  induction m with
  | zero =>
    simpa [rootSum,truncP_add] using hstep 0 hm
  | succ m ih =>
    have h (z : ℝ) : truncP (2*(m+1)+1) z =
        truncP (2*m+1) z + (central (2*(m+1))*z^(2*(m+1)) +
          central (2*(m+1)+1)*z^(2*(m+1)+1)) := by
      rw [truncP_add,show 2*(m+1) = 2*m+1+1 by omega,truncP_add (2*m+1),add_assoc]
    have hh : rootSum (m+1+1) = rootSum (m+1) + term (m+1) * (1-loss (m+1:ℕ)) :=
      sum_range_succ ..
    simp_rw [h, mul_add (1-gamma _) (truncP _ _)]
    rw [sum_add_distrib,hstep _ hm,ih (by omega),hh,mul_add]

theorem sqrt_sum : ∀ᶠ n : ℕ in atTop, grid n * (95809/100000) ≤
    ∑ k : Rung n, Real.sqrt (1-gamma k) := by
  obtain ⟨m,hm⟩ := root_limit
  filter_upwards [large_side (2*(m+1))] with n hn
  apply (mul_le_mul_of_nonneg_left hm (grid_pos n).le).trans
  rw [← root_grid hn]
  exact sum_le_sum fun k _ => sqrt_lower _ (abs_le.mp (gamma_bound k)).2

theorem pole_sqrt {z : ℝ} (hz : z ≤ 1) :
    (1+z) * pole z = 2 * pole z - Real.sqrt (1-z) := by
  rcases hz.eq_or_lt with rfl|h
  · simp
  have hq := Real.sqrt_pos.mpr (sub_pos.mpr h)
  unfold pole
  field_simp
  rw [Real.sq_sqrt (sub_nonneg.mpr h.le)]
  ring

theorem pole_linear : ∀ᶠ n : ℕ in atTop,
    (∑ k : Rung n, (1+gamma k) * pole (gamma k)) ≤ grid n * (161344/100000) := by
  filter_upwards [sqrt_sum,pole_sum] with n hs hp
  simp_rw [fun k : Rung n => pole_sqrt (abs_le.mp (gamma_bound k)).2]
  rw [sum_sub_distrib,← mul_sum]
  linarith

end Bilayer.Order
