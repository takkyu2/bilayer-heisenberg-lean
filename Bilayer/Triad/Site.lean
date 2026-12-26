module

public import Bilayer.Station.Family

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate
namespace Bilayer.Dynamic.Triad
open Translation Response Bilayer.Order
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}

variable {i j k l r b d : Site P} {u : Wave P} {z : ℂ}

theorem touch (h : i ≠ j) (u : Wave P) :
    X i (scalar i j u) = X j u - current i j u := by
  rw [← mul_apply_eq_comp,scalar,cross_X h,mul_sub,mul_add,← mul_assoc,
    ← mul_assoc,← mul_assoc,XX,one_mul,XT,XR]
  simp only [LinearMap.add_apply,LinearMap.sub_apply]
  abel

theorem exchange (v w : Wave P) (i j : Site P) :
    prodR (X i v) (X j w) = prodR (X j v) (X i w) := by
  rw [X_adj,X_adj,← mul_apply_eq_comp,← mul_apply_eq_comp,(X_X i j).eq]

theorem off (hi : i ≠ k) (hj : i ≠ l) (hk : j ≠ k) (hl : j ≠ l) :
    Commute (scalar i j) (scalar k l) := by
  by_cases h : k = l
  · subst l
    simp
  rw [scalar_swap h,scalar]
  have hx : Commute (X i * X j) (perm k l) :=
    (quiet_X hi hj).symm.mul_left (quiet_X hk hl).symm
  have ht : Commute (T i * T j) (perm k l) :=
    (quiet_T hi hj).symm.mul_left (quiet_T hk hl).symm
  have hr : Commute (R i * R j) (perm k l) :=
    (quiet_R hi hj).symm.mul_left (quiet_R hk hl).symm
  have hs := (hx.add_left ht).sub_left hr
  exact (hs.add_right hs).sub_right (Commute.one_right _)

theorem triple (hz : ‖z‖ = 1) (hu : aligned z u) (i j k l r b : Site P) :
    3 * prodR (X i (scalar k l u)) (X j (scalar r b u)) =
    prodR (scalar k l u) (scalar i j (scalar r b u)) := by
  rw [X_adj,three_axes hz (hu.scalar' k l) (hu.scalar' r b)]

end Bilayer.Dynamic.Triad
