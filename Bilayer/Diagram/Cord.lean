module

public import Bilayer.Cluster.Reference

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # Rescaled invariant bonds and their two contraction rules -/

variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j a b : R} {x y : Poly R} {z : ℝ}

def cord (z : ℝ) (i j : R) := (z:ℂ)^2 • metric i j
def trace (z : ℝ) (i j : R) : Op R := (1/(z:ℂ)^2) • tracePair i j

theorem cord_seed (hz : 0 < z) (h : i ≠ j) : cord z i j = (-2:ℂ) • seed z i j := by
  rw [seed_metric hz h,smul_smul,show (-2:ℂ)*(-(z:ℂ)^2/2) = (z:ℂ)^2 by ring]; rfl

theorem cord_swap (i j : R) (z : ℝ) : cord z i j = cord z j i := by
  rw [cord,metric_swap,cord]

@[simp] theorem cord_self (i : R) (z : ℝ) : cord z i i = 0 := by
  unfold cord metric
  rw [sum_eq_zero,smul_zero]
  intro a ha
  have h : Filled i (tile i a) := (lies_tile i (mem_colors.mp ha)).filled (by simp)
  rw [h.mul_zero h,smul_zero]

theorem lies_cord (i j : R) (z : ℝ) : Lies {i,j} (cord z i j) :=
  (lies_metric _ _).smul _

theorem cord_left (i j : R) (z : ℝ) : Filled i (cord z i j) :=
  (lies_cord _ _ _).filled (by simp)

theorem cord_right (i j : R) (z : ℝ) : Filled j (cord z i j) :=
  (lies_cord _ _ _).filled (by simp)

theorem cord_clear (h : i ≠ a) (h' : i ≠ b) (z : ℝ) : Clear i (cord z a b) :=
  (lies_cord _ _ _).clear (by simp [h,h'])

theorem pull_cord (hz : 0 < z) (e : Equiv.Perm R) (i j : R) :
    pull e (cord z i j) = cord z (e i) (e j) := by
  by_cases h : i = j
  · simp [h]
  rw [cord_seed hz h,map_smul,seed_pull hz h,cord_seed hz (e.injective.ne h)]

theorem total_cord (hz : 0 < z) (i j : R) : total (cord z i j) ≤ 3*q z := by
  by_cases h : i = j
  · simpa [h] using (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (q_pos hz).le)
  rw [cord_seed hz h,total_smul,seed_total hz h,norm_neg,Complex.norm_ofNat]
  exact le_of_eq (by ring)

theorem iso_cord (hz : 0 < z) (i j : R) : Isotropic (cord z i j) := by
  by_cases h : i = j
  · simp [h,Isotropic,EvenColors]
  rw [cord_seed hz h]
  constructor
  · rw [seed,pairOp,adjusted_eq,map_smul,paint_tilt,paint_edge h,paint_tilt,paint_one]
  intro a
  rw [seed,pairOp,adjusted_eq,map_smul,reflect_tilt,reflect_edge a h,reflect_tilt,reflect_one]

theorem trace_loop (hz : 0 < z) (h : i ≠ j) (hx : Clear i x) (hy : Clear j x) :
    trace z i j (cord z i j * x) = (3:ℂ) • x := by
  have hn : (z:ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  rw [trace,cord,LinearMap.smul_apply,smul_mul_assoc,map_smul,smul_smul,
    one_div,inv_mul_cancel₀ (pow_ne_zero _ hn),one_smul,trace_metric h hx hy]

theorem metric_join (h : i ≠ j) (ha : i ≠ a) (ha' : j ≠ a)
    (hb : i ≠ b) (hb' : j ≠ b) (hi : Clear i x) (hj : Clear j x) :
    tracePair i j (metric i a * metric j b * x) = metric a b * x := by
  simp only [metric,sum_mul,mul_sum,map_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [sum_eq_single_of_mem c hc]
  · simp only [smul_mul_assoc,mul_smul_comm,map_smul]
    rw [show tile i c * tile a c * (tile j c * tile b c) * x =
        tile i c * tile j c * (tile a c * tile b c * x) by ring,
      trace_tiles h (((clear_tile ha _).mul (clear_tile hb _)).mul hi)
        (((clear_tile ha' _).mul (clear_tile hb' _)).mul hj) (mem_colors.mp hc)
        (mem_colors.mp hc),ite_eq_left rfl,smul_smul,sq_pol,one_smul]
  intro d hd hdc
  simp only [smul_mul_assoc,mul_smul_comm,map_smul]
  rw [show tile i d * tile a d * (tile j c * tile b c) * x =
      tile i d * tile j c * (tile a d * tile b c * x) by ring,
    trace_tiles h (((clear_tile ha _).mul (clear_tile hb _)).mul hi)
      (((clear_tile ha' _).mul (clear_tile hb' _)).mul hj) (mem_colors.mp hd)
      (mem_colors.mp hc),ite_eq_right hdc,smul_zero,smul_zero]

theorem trace_join (hz : 0 < z) (h : i ≠ j) (ha : i ≠ a) (ha' : j ≠ a)
    (hb : i ≠ b) (hb' : j ≠ b) (hi : Clear i x) (hj : Clear j x) :
    trace z i j (cord z i a * cord z j b * x) = cord z a b * x := by
  have hn : (z:ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  simp only [cord,trace,LinearMap.smul_apply,smul_mul_assoc,mul_smul_comm,map_smul]
  rw [smul_smul,smul_smul,one_div,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hn),mul_one,
    metric_join h ha ha' hb hb' hi hj]

end Bilayer.Triplet.Cluster.Diagram
