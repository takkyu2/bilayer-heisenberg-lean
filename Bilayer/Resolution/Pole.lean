module

public import Bilayer.Resolution.Window

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Resolution
open Translation Response Bilayer.Order

variable {n : ℕ} {g : ℝ} {u : Wave (box n g)} {F : Finset Cell}


/-! # Size-independent upper bound off the Bragg mode -/

theorem corr_lower {P : Period} {u : Wave P} (hu : mass u = 1) (i j : Site P) :
    -(1/4) ≤ C u i j := by
  have h : -(mass u) ≤ ∑ σ, ‖u σ‖^2 * (spin (σ i) * spin (σ j)) := by
    rw [mass,← sum_neg_distrib]
    refine sum_le_sum fun σ _ => ?_
    have he : (-1 : ℝ) ≤ spin (σ i) * spin (σ j) := by
      cases σ i <;> cases σ j <;> norm_num [spin]
    simpa using mul_le_mul_of_nonneg_left he (sq_nonneg ‖u σ‖)
  rw [hu] at h
  rw [C_eq]
  linarith

theorem dir_upper {P : Period} {u : Wave P} (hu : mass u = 1) (d : Fin 5) :
    dirC u d ≤ 1/4 := by
  apply le_of_mul_le_mul_left _ (vol_pos P)
  rw [dirC_vol,vol_cells]
  have h := sum_le_sum (s:=univ) fun (r : Cells P) _ => corr_lower hu (src (r,d)) (dst (r,d))
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  linarith

theorem plane_upper {P : Period} {u : Wave P} (hu : mass u = 1) :
    planeC u ≤ 1/4 := by
  unfold planeC horiz vert
  linarith [dir_upper hu 1,dir_upper hu 2,dir_upper hu 3,dir_upper hu 4]

theorem bounded_IR (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (k : Rung n) :
    (1-gamma k) * intensity u (k,false)^2 ≤ 1 + g/4 := by
  have hf := infrared hn hg hu (k,false)
  simp only [lambda,zeta,parityM,sublatticeSign,Bool.false_eq_true,ite_false,one_mul,
    sub_self,mul_zero,add_zero] at hf
  have hγ := abs_le.mp (gamma_bound k)
  have h₁ := mul_le_mul_of_nonneg_left (plane_upper hu.1)
    (show 0 ≤ 4+4*gamma k by linarith)
  have h₂ := mul_le_mul_of_nonneg_left (show rungC u ≤ 1/4 from dir_upper hu.1 _)
    (show 0 ≤ g*(1+1) by positivity)
  have h₃ : intensity u (k,false) ≤ 2*structureF u (k,false) := by
    rw [structureF]
    linarith [intensity_nn u (flipM (k,false))]
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (intensity_nn _ _) h₃ 2)
    (sub_nonneg.mpr hγ.2)
  linarith

theorem intensity_bound (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    {k : Rung n} (hk : k ≠ 0) :
    intensity u (k,false) ≤ (1 + g) * pole (gamma k) := by
  have ht := sub_pos.mpr (gamma_lt hk)
  rw [pole,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt ht.le,mul_comm]
  exact (bounded_IR hn hg hu k).trans (by nlinarith [sq_nonneg g])


end Bilayer.Resolution
