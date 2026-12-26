module

public import Bilayer.Remesh.Atoms
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open XY.Square.Bands XY.Square.Bands.Ledger

namespace Bilayer.Remesh

variable {x y u v d : ℝ} {n m : ℕ} {w : Law} {M : Moments}

open Real

theorem chord (hx : x ∈ Set.Icc (0:ℝ) 1) (ht : u ∈ Set.Icc (0:ℝ) 1) :
    u^2 * (1-cos (π*x)) ≤ 1-cos (π*(u*x)) := by
  have ha : π*x/2 ∈ Set.Icc (0:ℝ) π :=
    ⟨div_nonneg (mul_nonneg pi_pos.le hx.1) (by norm_num),
     (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
       (by linarith only [pi_pos,mul_le_mul_of_nonneg_left hx.2 pi_pos.le])⟩
  have h := strictConcaveOn_sin_Icc.concaveOn.2 ha ⟨le_rfl,pi_pos.le⟩
    ht.1 (sub_nonneg.mpr ht.2) (by ring)
  simp only [smul_eq_mul,sin_zero,mul_zero,add_zero] at h
  have hs := pow_le_pow_left₀ (mul_nonneg ht.1 (sin_nonneg_of_mem_Icc ha)) h 2
  have e (z : ℝ) : 1 - cos (2*z) = 2 * sin z ^ 2 := by
    rw [cos_two_mul']
    linarith only [sin_sq_add_cos_sq z]
  rw [mul_pow] at hs
  have e' := e (π*x/2)
  have e'' := e (u*(π*x/2))
  rw [show 2*(π*x/2) = π*x by ring] at e'
  rw [show 2*(u*(π*x/2)) = π*(u*x) by ring] at e''
  rw [e',e'']
  linarith only [hs]

theorem contract (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (ht : u ∈ Set.Icc (0:ℝ) 1) :
    u^2 * (1-dispersion x y) ≤ 1-dispersion (u*x) (u*y) := by
  unfold dispersion
  linarith only [chord hx ht,chord hy ht]

theorem room (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (ht : u ∈ Set.Icc (0:ℝ) 1) (hp : 0 < max x y) (hd : 0 < d)
    (hd' : d ≤ 1/2) (hu : 1-d/8 ≤ u) :
    (1-d) * (1/(8*(1-dispersion (u*x) (u*y)))) + d * (1/32) ≤
      1/(8*(1-dispersion x y)) := by
  have he : 0 < 1-dispersion x y := lt_of_lt_of_le (sq_pos_of_pos hp) (gap_max hx hy)
  have hf := contract hx hy ht
  have ht' : 0 < u := by linarith
  have hh : 1-d ≤ (1-d/2)*u^2 := by
    have h₂ : 1-d/4 ≤ u^2 := by nlinarith only [sq_nonneg (1-u),hu]
    linarith only [mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ 1-d/2),sq_nonneg d,hd]
  have hf' := lt_of_lt_of_le (mul_pos (sq_pos_of_pos ht') he) hf
  have hi : (1-d) * (1/(8*(1-dispersion (u*x) (u*y)))) ≤
      (1-d/2)*(1/(8*(1-dispersion x y))) := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hf (by linarith : 0 ≤ 1-d/2),
      mul_le_mul_of_nonneg_right hh he.le]
  have hj : 1/16 ≤ 1/(8*(1-dispersion x y)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    unfold dispersion
    linarith only [neg_one_le_cos (π*x),neg_one_le_cos (π*y)]
  linarith only [hi,mul_le_mul_of_nonneg_left hj hd.le]

end Bilayer.Remesh
