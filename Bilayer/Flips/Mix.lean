module

public import Bilayer.Flips.Spin

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic.Flips
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}
variable {i j k l : Site P} {u : Wave P} {z : ℂ}

def diag (u : Wave P) (i j k l : Site P) :=
  avg u (X i * (X j * (X k * X l)))

def mixed (u : Wave P) (i j k l : Site P) :=
  avg u (T i * (T j * (X k * X l)))

theorem diag_middle (u : Wave P) (i j k l : Site P) :
    diag u i j k l = diag u i k j l := by rw [diag,(X_X j k).left_comm]; rfl

theorem diag_roll (u : Wave P) (i j k l : Site P) :
    diag u i j k l = diag u i l j k := by
  rw [diag,(X_X k l).eq,(X_X j l).left_comm]
  rfl

theorem sum_three (h : Singlet u) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    diag u i j k l = mixed u i j k l + mixed u i k j l + mixed u i l j k := by
  have ht := no_cost h (T i * (X j * (X k * X l)))
  simp only [product,drift_T,drift_X,mul_add,add_mul,← zero_sub,sub_mul,mul_sub,zero_mul,mul_zero,
    (X_T hjk).left_comm,(X_T hkl).eq,(X_T hjl).left_comm] at ht
  simp only [avg,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.zero_apply,add_right,sub_right] at ht
  rw [show prodR u 0 = 0 by simp [prodR,pairing]] at ht
  unfold mixed diag avg
  linarith only [ht]

theorem x_sector (h : Sector 0 u) (i : Site P) : Sector 0 (X i u) :=
  fun σ hσ => by simp [h σ hσ]

theorem combine (hz : ‖z‖ = 1) (hu : aligned z u) (i j k l : Site P) :
    twoD u i j k l = 3 * (diag u i j k l + 2 * mixed u i j k l) := by
  have hx := three_axes hz (hu.scalar' i j) hu k l
  have h := skew_equal_toggle hu.1 (x_sector (x_sector hu.1 l) k) i j
  rw [R_adj,T_adj] at h
  simp only [twoD,diag,mixed,avg,mul_apply_eq_comp]
  rw [← hx,scalar_adj]
  simp only [scalar,LinearMap.sub_apply,LinearMap.add_apply,mul_apply_eq_comp,sub_right,add_right]
  linarith only [h]

end Bilayer.Dynamic.Flips
