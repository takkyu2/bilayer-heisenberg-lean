module

public import Bilayer.Tight.Reflect

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function Translation

variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j : R} {x y : Poly R} {M : Finset R} {z u a b B H : ℝ}

/-! # The vacuum return pays part of the scattering cost -/

def portion (u : ℝ) := 3*u/4

def recoil (z u : ℝ) (i j : R) (x : Poly R) :=
  hit i (pairOp z i j x) + deposit z u i j * away i (pairOp z i j x)

theorem recoil_eq (hz : 0 < z) (h : i ≠ j) (hi : Filled i x) (hj : Filled j x) (u : ℝ) :
    recoil z u i j x =
      (↑(1-portion u):ℂ) • hit i (pairOp z i j x) +
      (↑(portion u/2):ℂ) • reflectPair i j (pull (Equiv.swap i j) x) := by
  have hz' : (z:ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  rw [recoil,pair_hit hz h hi hj,pair_return hz h hi hj,reflectPair_apply,
    trace_trade h,deposit,seed_metric hz h,smul_mul_assoc,smul_mul_assoc,
    mul_smul_comm,scatt_apply,portion]
  push_cast
  rw [smul_smul (-(z:ℂ)^2/2),show (-(z:ℂ)^2/2)*(-1/(2*(z:ℂ)^2)) = 1/4 by
    field_simp; norm_num]
  module

theorem recoil_le (hz : 0 < z) (hu : 0 ≤ u) (hu' : u ≤ 1) (h : i ≠ j)
    (hi : Filled i x) (hj : Filled j x) :
    total (recoil z u i j x) ≤
      (1-portion u) * total (hit i (pairOp z i j x)) + portion u/2 * total x := by
  have hl : 0 ≤ 1-portion u := by unfold portion; linarith
  have hr : 0 ≤ portion u/2 := by unfold portion; positivity
  have h₁ := pull_hit (Equiv.swap i j) j x
  have h₂ := pull_hit (Equiv.swap i j) i x
  rw [hj,Equiv.swap_apply_right] at h₁
  rw [hi,Equiv.swap_apply_left] at h₂
  have he := total_reflectPair h (show Filled i _ from h₁.symm) h₂.symm
  rw [total_pull] at he
  rw [recoil_eq hz h hi hj]
  refine (total_add _ _).trans ?_
  rw [total_smul,total_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hl,abs_of_nonneg hr]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he hr)

end Bilayer.Triplet.Cluster
