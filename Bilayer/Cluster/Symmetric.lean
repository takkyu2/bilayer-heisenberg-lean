module

public import Bilayer.Cluster.Hopping

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

variable {R : Type} [Fintype R] [DecidableEq R]

/-! # The symmetric projection has norm at most √(2/3) on a product -/

variable {i j : R} {x y : Poly R} {M N : Finset R}

theorem form_trade_le (h : i ≠ j) (hm : Lies M x) (hn : Lies N y)
    (hi : Filled i x) (hj : Clear j x) (hi' : Filled i y) (hj' : Clear j y)
    (hx : Isotropic x) :
    (form (x * pull (Equiv.swap i j) y) (y * pull (Equiv.swap i j) x)).re ≤
       (amp x ^ 2 / 3) * amp y ^ 2 := by
  rw [form_trade h hi hj hi' hj',Complex.re_sum,← amp_slices hi',mul_sum]
  refine sum_le_sum fun a ha => ?_
  by_cases hd : Disjoint (M.erase i) (N.erase i)
  · rw [sum_eq_single_of_mem a ha]
    · rw [mul_comm (slice i a y),← amp_sq_eq,amp_mul (lies_slice hm i a) (lies_slice hn i a) hd,
        mul_pow,amp_slice hx.1 hi (mem_colors.mp ha)]
    intro b hb he
    rw [mul_comm (slice i a y),form_mul (lies_slice hm i _) (lies_slice hn i _)
      (lies_slice hm i _) (lies_slice hn i _) hd,
      form_slice_zero hx.2 (mem_colors.mp ha) (mem_colors.mp hb) (Ne.symm he),zero_mul]
  have he (b : Color) := (lies_slice hm i a).mul_zero (lies_slice hn i b) hd
  simp [he,form]
  positivity

theorem amp_add_sq (x y : Poly R) :
    amp (x+y)^2 = amp x^2 + amp y^2 + 2 * (form x y).re := by
  have e : (form y x).re = (form x y).re := by rw [form_comm,Complex.conj_re]
  have aux (u v w : Poly R) : form (u+v) w = form u w + form v w := by
    simp [form,add_mul,sum_add_distrib]
  have aux' (u v w : Poly R) : form u (v+w) = form u v + form u w := by
    simp [form,mul_add,sum_add_distrib]
  rw [amp_sq_eq,aux,aux',aux',Complex.add_re,Complex.add_re,Complex.add_re,
    e,← amp_sq_eq,← amp_sq_eq]
  ring

theorem trade_pure (h : i ≠ j) (hm : Lies M x) (hn : Lies N y)
    (hi : Filled i x) (hj : Clear j x) (hi' : Filled i y) (hj' : Clear j y)
    (hx : Isotropic x) :
    total (x * pull (Equiv.swap i j) y + y * pull (Equiv.swap i j) x) ≤
      (817/500) * total x * total y := by
  by_cases ex : x = 0
  · simp [ex]
  by_cases ey : y = 0
  · simp [ey]
  have h₁ : i ∈ M := by
    by_contra hu; exact ex ((show hit i x = x from hi).symm.trans (hm.clear hu))
  have h₂ : i ∈ N := by
    by_contra hu; exact ey ((show hit i y = y from hi').symm.trans (hn.clear hu))
  have eq : N ∪ insert j (M.erase i) = M ∪ insert j (N.erase i) := by
    ext k
    by_cases e : k = i
    · simp [e,h₁,h₂]
    simp [e]; tauto
  have ha := hm.mul (lies_trade h hn hi' hj')
  have hb := hn.mul (lies_trade h hm hi hj)
  rw [eq] at hb
  have hₐ := total_mul x (pull (Equiv.swap i j) y)
  have hᵦ := total_mul y (pull (Equiv.swap i j) x)
  rw [ha.total,total_pull,hm.total,hn.total] at hₐ
  rw [hb.total,total_pull,hm.total,hn.total,mul_comm (amp y)] at hᵦ
  rw [(ha.add hb).total,hm.total,hn.total]
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by positivity) (amp_nonneg _)) (amp_nonneg _))
  rw [amp_add_sq]
  nlinarith [pow_le_pow_left₀ (amp_nonneg _) hₐ 2,pow_le_pow_left₀ (amp_nonneg _) hᵦ 2,
    form_trade_le h hm hn hi hj hi' hj' hx,sq_nonneg (amp x * amp y)]

theorem joint_hop {z : ℝ} (hz : 0 < z) (h : i ≠ j) (hi : Filled i x) (hj : Clear j x)
    (hi' : Filled i y) (hj' : Clear j y) (hx : Isotropic x) :
    total (x * pairOp z i j y + pairOp z i j x * y) ≤
      (817/1000) * total x * total y := by
  let P := pull (Equiv.swap i j)
  have he : x * pairOp z i j y + pairOp z i j x * y =
      (-1/2:ℂ) • (x * P y + y * P x) := by
    rw [pair_move hz h hi hj,pair_move hz h hi' hj',LinearMap.smul_apply,LinearMap.smul_apply,
      mul_smul_comm,smul_mul_assoc,mul_comm (pull _ x),smul_add]
  rw [he,total_smul]
  have hu : (x * P y + y * P x) = ∑ M, ∑ N, (slab M x * P (slab N y) + slab N y * P (slab M x)) := by
    simp only [sum_add_distrib,← mul_sum,← map_sum,← sum_mul,sum_slab]
  rw [hu]
  have hh : total (∑ M, ∑ N, (slab M x * P (slab N y) + slab N y * P (slab M x))) ≤
      (817/500) * total x * total y := by
    conv_rhs => rw [← sum_total_slab x,mul_sum,sum_mul,← sum_total_slab y]
    refine (total_sum _ _).trans (sum_le_sum fun M _ => ?_)
    rw [mul_sum]
    exact (total_sum _ _).trans (sum_le_sum fun N _ =>
      trade_pure h (lies_slab M _) (lies_slab N _) (filled_slab hi M) (clear_slab hj M)
        (filled_slab hi' N) (clear_slab hj' N) (hx.restrict M))
  rw [norm_div,norm_neg,norm_one,Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)

end Bilayer.Triplet.Cluster
