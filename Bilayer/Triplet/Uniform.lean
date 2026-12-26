module

public import Bilayer.Triplet.Palette

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


variable {R : Type} [Fintype R] [DecidableEq R]

/-! # One third of the triplet weight occurs in any fixed colour -/

variable {i j : R} {x y : Poly R}

def charge (a b : Color) (A B : ℝ) := if a = b then A else B

theorem charge_cycle (A B : ℝ) {a b : Color} (ha : a ≠ 0) (hb : b ≠ 0) :
    charge a b A B + charge (cycle3 a) b A B + charge (cycle3 (cycle3 a)) b A B =
    A + 2*B := by
  fin_cases a <;> fin_cases b <;> norm_num [charge,cycle3] at * <;> ring

theorem charge_sum (A B : ℝ) (hi : Filled i x) (hx : paint x = x)
    {b : Color} (hb : b ≠ 0) :
    ∑ k, ‖x k‖ * charge (k i) b A B = total x * ((A + 2*B)/3) := by
  have he (F : Color → ℝ) : ∑ k, ‖x k‖ * F (k i) =
      ∑ k, ‖x k‖ * F (cycle3 (k i)) := by
    refine Fintype.sum_equiv chroma.symm _ _ fun k => ?_
    obtain ⟨l,rfl⟩ := chroma.surjective k
    have h := paint_coeff x l
    rw [hx] at h
    rw [Equiv.symm_apply_apply,h,norm_mul,tint_norm,one_mul,chroma_at]
  let f := fun a => charge a b A B
  have h₁ := he f
  have h₂ := he (fun a => f (cycle3 a))
  dsimp only [f] at h₁ h₂
  have h : (∑ k, ‖x k‖ * charge (k i) b A B) +
      (∑ k, ‖x k‖ * charge (cycle3 (k i)) b A B) +
      (∑ k, ‖x k‖ * charge (cycle3 (cycle3 (k i))) b A B) = total x * (A + 2*B) := by
    rw [← sum_add_distrib,← sum_add_distrib,total,sum_mul]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : x k = 0
    · simp [hk]
    rw [← mul_add,← mul_add,charge_cycle A B (hi.coeff hk) hb]
  linarith

theorem charge_prod {W : Op R} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hi : Filled i x) (hj : Clear j x) (hx : paint x = x)
    (hi' : Clear i y) (hj' : Filled j y)
    (h : ∀ k : Key R, k i ≠ 0 → k j ≠ 0 → total (W (ket k)) ≤ charge (k i) (k j) A B) :
    total (W (x*y)) ≤ ((A + 2*B)/3) * total x * total y := by
  have hk (l : Key R) (hl : y l ≠ 0) :
      total (W (x * ket l)) ≤ total x * ((A + 2*B)/3) := by
    rw [← charge_sum A B hi hx (hj'.coeff hl)]
    conv_lhs => rw [← expand x,sum_mul,map_sum]
    refine (total_sum _ _).trans (sum_le_sum fun k _ => ?_)
    rw [smul_mul_assoc,map_smul,total_smul]
    by_cases hk : x k = 0
    · simp [hk]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [ket_mul]
    split
    · have he₁ : (k ⊔ l) i = k i := by simp [Pi.sup_apply,hi'.coeff hl]
      have he₂ : (k ⊔ l) j = l j := by simp [Pi.sup_apply,hj.coeff hk]
      simpa only [he₁,he₂] using h (k ⊔ l)
        (by rw [he₁]; exact hi.coeff hk) (by rw [he₂]; exact hj'.coeff hl)
    · rw [map_zero,total_zero]
      unfold charge; split <;> assumption
  conv_lhs => rw [← expand y,mul_sum,map_sum]
  rw [mul_comm _ (total x)]
  conv_rhs => arg 2; unfold total
  rw [mul_sum]
  refine (total_sum _ _).trans (sum_le_sum fun l _ => ?_)
  by_cases hl : y l = 0
  · simp [hl]
  rw [mul_smul_comm,map_smul,total_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hk l hl) (norm_nonneg _)

variable {z : ℝ}

theorem match_prod (hz : 0 < z) (h : i ≠ j) (hi : Filled i x) (hj : Clear j x)
    (hx : paint x = x) (hi' : Clear i y) (hj' : Filled j y) :
    let v := pairOp z i j (x*y)
    total (away i v) ≤ (1/(6*z^2)) * total x * total y ∧
    total (hit i v) ≤ (2/3) * total x * total y := by
  constructor
  · refine (charge_prod (W:=away i ∘ₗ pairOp z i j) (A:=1/(2*z^2)) (B:=0)
      (by positivity) le_rfl hi hj hx hi' hj' ?_).trans_eq (by ring)
    intro k hi hj
    rw [LinearMap.comp_apply,charge]
    split
    · exact (col_double hz h hi hj).2.1
    next he =>
      rw [away_eq,col_distinct hz h he,map_smul,hit_write_left,ite_eq_right hj,sub_self,total_zero]
  · refine (charge_prod (W:=hit i ∘ₗ pairOp z i j) (A:=1) (B:=1/2)
      (by norm_num) (by norm_num) hi hj hx hi' hj' ?_).trans_eq (by ring)
    intro k hi hj
    rw [LinearMap.comp_apply,charge]
    split
    · exact (col_double hz h hi hj).2.2
    next he =>
      exact (total_hit _ _).trans_eq (norm_distinct hz h he)

end Bilayer.Triplet
