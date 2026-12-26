module

public import Bilayer.Triplet.Overlap

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Counting blocked pairs with a common root -/

def overlap (N : Finset R) (x : Poly R) (j : R) :=
  ∑ k ∈ N.erase j, total (hit k (hit j x))

def deg (N : Finset R) (a : Key R) := (N ∩ occ a).card

theorem count_hits (N : Finset R) (x : Poly R) :
    ∑ j ∈ N, total (hit j x) = ∑ a, (deg N a:ℝ) * ‖x a‖ := by
  simp only [total,hit_apply,apply_ite (fun y : ℂ => ‖y‖),norm_zero]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  congr 2

theorem count_twice (N : Finset R) (x : Poly R) :
    ∑ j ∈ N, overlap N x j + ∑ j ∈ N, total (hit j x) =
      ∑ a, (deg N a:ℝ)^2 * ‖x a‖ := by
  rw [← sum_add_distrib]
  have h (j : R) (hj : j ∈ N) :
      overlap N x j + total (hit j x) = ∑ k ∈ N, total (hit k (hit j x)) := by
    rw [← add_sum_erase _ _ hj,hit_twice,add_comm,overlap]
  rw [sum_congr rfl h]
  simp only [count_hits,hit_apply,apply_ite (fun y : ℂ => ‖y‖),norm_zero,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc,sq]
  congr 3

theorem deg_lower (m d : ℕ) :
    2*(m:ℝ)*d - m*(m+1) + d ≤ (d:ℝ)^2 := by
  by_cases h : d ≤ m
  · have hm : (d:ℝ) ≤ m := by exact_mod_cast h
    nlinarith [sq_nonneg ((d:ℝ)-m)]
  have hm : (m:ℝ) + 1 ≤ d := by exact_mod_cast (show m+1 ≤ d by omega)
  nlinarith [mul_nonneg (sub_nonneg.mpr (show (m:ℝ) ≤ d by linarith)) (sub_nonneg.mpr hm)]

theorem overlap_bound (m : ℕ) (N : Finset R) (x : Poly R) :
    2*(m:ℝ)*(∑ j ∈ N, total (hit j x)) - m*(m+1)*total x ≤ ∑ j ∈ N, overlap N x j := by
  rw [← add_le_add_iff_right (∑ j ∈ N, total (hit j x))]
  rw [count_twice,count_hits,total,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  linear_combination mul_le_mul_of_nonneg_right (deg_lower m (deg N a)) (norm_nonneg (x a))

end Bilayer.Triplet
