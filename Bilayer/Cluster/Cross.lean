module

public import Bilayer.Cluster.Product

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Two contractions sharing exactly one rung -/

variable {a b : Color} {i j k : R} {x y : Poly R}

theorem form_tile_right (i : R) (ha : a ≠ 0) (x y : Poly R) :
    form x (tile i a * y) = form (slice i a x) y := by
  rw [form_comm,form_tile_adjoint i ha,← form_comm]

theorem slice_tile_other (h : j ≠ k) (a : Color) (hb : b ≠ 0) (x : Poly R) :
    slice j a (tile k b * x) = tile k b * slice j a x := by
  induction x using induction_on with
  | sum f ih => simp only [mul_sum,map_sum,ih]
  | scale c u ih => rw [mul_smul_comm,map_smul,ih,map_smul,mul_smul_comm]
  | basis l =>
    by_cases hk : l k = 0 <;> by_cases hj : l j = a <;>
      simp [tile_ket k hb,slice_ket,h,h.symm,hk,hj]
    rw [update_comm h.symm]

theorem amp_slices_le (i : R) (x : Poly R) :
    (∑ a ∈ colors, amp (slice i a x)^2) ≤ amp x ^ 2 := by
  rw [← amp_frame i _ (fun _ _ => clear_slice _ _ _)]
  rw [frame,← hit_tiles,amp_sq,amp_sq]
  refine sum_le_sum fun k _ => ?_
  rw [hit_apply]
  split <;> simp

theorem form_cross (_h : i ≠ j) (h' : i ≠ k) (he : j ≠ k)
    (hy : Clear i y) (x : Poly R) :
    form (metric i j * x) (metric i k * y) =
      ∑ a ∈ colors, form (slice k a x) (slice j a y) := by
  rw [metric,metric,sum_mul,sum_mul,form_sum_left]
  refine sum_congr rfl fun a ha => ?_
  have hn := mem_colors.mp ha
  rw [form_sum_right,sum_eq_single_of_mem a ha]
  · rw [smul_mul_assoc,smul_mul_assoc,form_smul_left,form_smul_right,
      mul_assoc,mul_assoc, form_tile i hn hn _ ((clear_tile h' _).mul hy),
      ite_eq_left rfl,← mul_assoc]
    simp only [map_intCast,sq_pol,one_mul]
    rw [form_tile_adjoint j hn, slice_tile_other he a hn,form_tile_right k hn]
  intro b hb hab
  rw [smul_mul_assoc,smul_mul_assoc,form_smul_left,form_smul_right,
    mul_assoc,mul_assoc,form_tile i hn (mem_colors.mp hb) _ ((clear_tile h' _).mul hy),
    ite_eq_right hab,mul_zero,mul_zero]

theorem form_cross_le (h : i ≠ j) (h' : i ≠ k) (he : j ≠ k)
    (hy : Clear i y) (x : Poly R) :
    (form (metric i j * x) (metric i k * y)).re ≤ amp x * amp y := by
  rw [form_cross h h' he hy]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  refine (sum_le_sum fun _ _ => form_le _ _).trans
    ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
  exact mul_le_mul ((Real.sqrt_le_iff).mpr ⟨amp_nonneg _,amp_slices_le _ _⟩)
    ((Real.sqrt_le_iff).mpr ⟨amp_nonneg _,amp_slices_le _ _⟩)
    (Real.sqrt_nonneg _) (amp_nonneg _)

end Bilayer.Triplet.Cluster
