module

public import Bilayer.Triplet.Size

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Site derivations and the triplet-number operator -/

def hit (i : R) : Module.End ℂ (Poly R) where
  toFun x := ⟨fun k => if i ∈ occ k then x k else 0⟩
  map_add' x y := by ext k; dsimp; split <;> simp
  map_smul' c x := by ext k; dsimp; split <;> simp

theorem hit_apply (i : R) (x : Poly R) (k : Key R) : hit i x k =
    if i ∈ occ k then x k else 0 := rfl

@[simp] theorem hit_twice (i : R) (x : Poly R) : hit i (hit i x) = hit i x := by
  ext k
  simp only [hit_apply]
  split <;> rfl

theorem hit_comm (i j : R) (x : Poly R) : hit i (hit j x) = hit j (hit i x) := by
  ext k
  simp only [hit_apply]
  split <;> split <;> rfl

@[simp] theorem hit_one (i : R) : hit i (1 : Poly R) = 0 := by
  ext k
  by_cases hk : k = 0 <;> simp [hit_apply,hk]

theorem hit_ket (i : R) (k : Key R) :
    hit i (ket k) = if i ∈ occ k then ket k else 0 := by
  ext l
  by_cases hl : l = k
  · subst l
    by_cases h : i ∈ occ k <;> simp only [hit_apply, h, ↓reduceIte, zero_apply]
  · by_cases h : i ∈ occ k <;> simp [hit_apply, h, hl]

theorem hit_mul (i : R) (x y : Poly R) : hit i (x*y) = hit i x * y + x * hit i y := by
  induction x using induction_on with
  | sum f ih => simp only [sum_mul, map_sum, ih, sum_add_distrib]
  | scale c x ih => rw [smul_mul_assoc,map_smul,ih,smul_add,map_smul,smul_mul_assoc,smul_mul_assoc]
  | basis k =>
    induction y using induction_on with
    | sum f ih => simp only [mul_sum, map_sum, ih, sum_add_distrib]
    | scale c y ih => rw [mul_smul_comm,map_smul,ih,smul_add,map_smul,mul_smul_comm,mul_smul_comm]
    | basis l =>
      by_cases hk : i ∈ occ k <;> by_cases hl : i ∈ occ l
      · have hh : ¬Disjoint (occ k) (occ l) := fun h => disjoint_left.mp h hk hl
        simp only [ket_mul,hit_ket,hk,hl,hh,↓reduceIte,map_zero,zero_add]
      all_goals
        by_cases hh : Disjoint (occ k) (occ l) <;>
          simp only [ket_mul, hit_ket, occ_join, mem_union, hk, hl, hh, ↓reduceIte,
            map_zero, zero_mul, mul_zero, add_zero, zero_add, true_or, or_true, false_or]

theorem hit_annihilate (i : R) (x y : Poly R) : hit i x * hit i y = 0 := by
  have h := congrArg (hit i) (hit_mul i x y)
  rw [hit_twice, hit_mul i x y, map_add, hit_mul, hit_mul, hit_twice, hit_twice] at h
  have h' : hit i x * hit i y + hit i x * hit i y = 0 := by
    linear_combination -h
  ext k
  have h'' := congrArg (fun p : Poly R => p k) h'
  exact add_self_eq_zero.mp (show _ + _ = (0:ℂ) from h'')

def away (i : R) : Module.End ℂ (Poly R) := 1 - hit i

theorem away_eq (i : R) (x : Poly R) : away i x = x - hit i x := rfl

theorem away_apply (i : R) (x : Poly R) (k : Key R) :
    away i x k = if i ∈ occ k then 0 else x k := by
  rw [away_eq, sub_apply, hit_apply]
  split <;> simp

theorem hit_away_comm (i j : R) (x : Poly R) : hit i (away j x) = away j (hit i x) := by
  rw [away_eq, map_sub, hit_comm, away_eq]

@[simp] theorem hit_away (i : R) (x : Poly R) : hit i (away i x) = 0 := by
  rw [away_eq, map_sub, hit_twice, sub_self]

@[simp] theorem away_one (i : R) : away i (1 : Poly R) = 1 := by rw [away_eq,hit_one,sub_zero]

@[simp] theorem away_mul (i : R) (x y : Poly R) :
    away i (x*y) = away i x * away i y := by
  rw [away_eq, away_eq, away_eq, hit_mul, sub_mul, mul_sub, mul_sub, hit_annihilate]
  ring

theorem total_split (i : R) (x : Poly R) :
    total x = total (away i x) + total (hit i x) := by
  simp only [total, away_apply, hit_apply, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  split <;> simp

theorem total_away (i : R) (x : Poly R) : total (away i x) ≤ total x :=
  (le_add_of_nonneg_right (total_nonneg (hit i x))).trans_eq (total_split i x).symm

theorem total_hit (i : R) (x : Poly R) : total (hit i x) ≤ total x :=
  (le_add_of_nonneg_left (total_nonneg (away i x))).trans_eq (total_split i x).symm

def number : Module.End ℂ (Poly R) := ∑ i : R, hit i

theorem number_eq (x : Poly R) : number x = ∑ i, hit i x := by rw [number,LinearMap.sum_apply]

@[simp] theorem number_apply (x : Poly R) (k : Key R) :
    number x k = (size k : ℂ) * x k := by
  rw [number_eq, Triplet.sum_apply]
  simp only [hit_apply, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, size]

theorem number_ket (k : Key R) : number (ket k) = (size k : ℂ) • ket k := by
  ext l
  by_cases h : l = k <;> simp [h]

theorem number_mul (x y : Poly R) : number (x*y) = number x*y + x * number y := by
  simp only [number_eq, hit_mul, sum_add_distrib, sum_mul, mul_sum]

theorem total_number (x : Poly R) :
    total (number x) = ∑ k, (size k : ℝ) * ‖x k‖ := by simp [total]

theorem total_number_eq (x : Poly R) : total (number x) = ∑ i, total (hit i x) := by
  rw [total_number]
  simp only [total, hit_apply]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [apply_ite norm, norm_zero, sum_ite_mem, univ_inter, size, sum_const, nsmul_eq_mul]

theorem total_le_number {x : Poly R} (h : x 0 = 0) : total x ≤ total (number x) := by
  rw [total_number]
  refine sum_le_sum fun k _ => ?_
  by_cases hk : k = 0
  · simp [hk,h]
  · exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast size_pos hk)

end Bilayer.Triplet
