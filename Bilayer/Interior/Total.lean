module

public import Bilayer.Interior.Amp

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Interior
open Function Marker

variable {R : Type} [Fintype R] [DecidableEq R]
variable {x y w v x' y' : Poly R} {i j : R} {M N S : Finset R}
variable {z u : ℝ}

theorem ends (hm : Lies M x) (hi : Filled i x) (hj : Clear j x) (hx : x ≠ 0) :
    i ∈ M ∧ j ∉ M := by
  constructor
  · by_contra e
    exact hx ((show hit i x = x from hi).symm.trans (hm.clear e))
  exact fun e => hx ((show hit j x = x from hm.filled e).symm.trans hj)

theorem component (h : i ≠ j) (hs : Lies S v) (hi : i ∈ S) (hj : j ∈ S)
    (hm : Lies M x) (hn : Lies N y) (hx : EndPiece i j x) (hy : EndPiece j i y) :
    total (mix i j x y v) ≤ total x * total y *
      (61/100*total (tracePair i j v) + Real.sqrt 3/3*total v) := by
  by_cases ex : x = 0
  · simp [ex,mix]
  by_cases ey : y = 0
  · simp [ey,mix]
  obtain ⟨hi',hj'⟩ := ends hm hx.1 hx.2.1 ex
  obtain ⟨hj'',hi''⟩ := ends hn hy.1 hy.2.1 ey
  exact pure_bound h hm hn hs hi hj hx.1 hy.1 hx.2.1 hy.2.1 hx.2.2 hy.2.2 hi' hj'' hj' hi''

theorem total_mix (h : i ≠ j) (hs : Lies S v) (hi : i ∈ S) (hj : j ∈ S)
    (hx : EndPiece i j x) (hy : EndPiece j i y) :
    total (mix i j x y v) ≤ total x * total y *
      (61/100*total (tracePair i j v) + Real.sqrt 3/3*total v) := by
  have he : mix i j x y v = ∑ M, ∑ N, mix i j (slab M x) (slab N y) v := by
    simp only [mix,sum_sub_distrib,← mul_sum,← map_sum,← sum_mul,sum_slab]
  rw [he]
  conv_rhs => rw [← sum_total_slab x,sum_mul,sum_mul,← sum_total_slab y]
  refine (total_sum _ _).trans (sum_le_sum fun M _ => ?_)
  rw [mul_sum,sum_mul]
  exact (total_sum _ _).trans (sum_le_sum fun N _ =>
    component h hs hi hj (lies_slab M _) (lies_slab N _)
      ⟨filled_slab hx.1 M,clear_slab hx.2.1 M,hx.2.2.restrict M⟩
      ⟨filled_slab hy.1 N,clear_slab hy.2.1 N,hy.2.2.restrict N⟩)

theorem total_diff (hz : 0 < z) (h : i ≠ j) (hs : Lies S v) (hi : i ∈ S) (hj : j ∈ S)
    (hx : EndPiece i j x) (hy : EndPiece j i y) :
    total (x*y*sink z i j v - sink z i j (x*y)*v) ≤
      61/100*total x * total y * (1/(2*z^2)*total (tracePair i j v)) +
        (total x*total y/3)/(2*q z)*total v := by
  have he : x*y*sink z i j v - sink z i j (x*y)*v =
      (-1/(2*(z:ℂ)^2)) • mix i j x y v := by
    rw [sink,LinearMap.comp_apply,LinearMap.comp_apply,pair_return hz h (hs.filled hi)
      (hs.filled hj),pair_return hz h (hx.1.mul y) (hy.1.mul_right x),mix,smul_sub,
      mul_smul_comm,smul_mul_assoc]
  rw [he,total_smul,norm_div,norm_neg,norm_one,norm_mul,Complex.norm_ofNat,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz]
  refine (mul_le_mul_of_nonneg_left (total_mix h hs hi hj hx hy) (by positivity)).trans_eq ?_
  unfold q
  field_simp

end Bilayer.Triplet.Cluster.Interior
