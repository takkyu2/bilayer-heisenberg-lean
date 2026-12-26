module

public import Bilayer.Triplet.Creation

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


variable {R : Type} [Fintype R] [DecidableEq R]

/-! ## Size, vacuum and coefficient sum -/

def size (k : Key R) := (occ k).card

omit [DecidableEq R] in
@[simp] theorem size_zero_iff (k : Key R) : size k = 0 ↔ k = 0 := by
  simp [size, Finset.card_eq_zero]

omit [DecidableEq R] in
@[simp] theorem size_zero : size (0 : Key R) = 0 := by simp

omit [DecidableEq R] in
theorem size_pos {k : Key R} (h : k ≠ 0) : 0 < size k :=
  Nat.pos_of_ne_zero (mt (size_zero_iff k).mp h)

theorem size_add {k l : Key R} (h : Disjoint (occ k) (occ l)) :
    size (k ⊔ l) = size k + size l := by
  simp only [size, occ_join, card_union_of_disjoint h]

omit [DecidableEq R] in
theorem size_le (k : Key R) : size k ≤ Fintype.card R := card_le_univ _

@[simp] theorem vac_mul (x y : Poly R) : (x * y) 0 = x 0 * y 0 := by
  rw [mul_expand, Triplet.sum_apply, sum_eq_single (0 : Key R)]
  · simp [times, mul_ite]
  · intro k _ hk
    rw [Triplet.sum_apply]
    refine sum_eq_zero fun j _ => ?_
    have h : (0 : Key R) ≠ k ⊔ j := fun e => hk (join_eq_zero.mp e.symm).1
    unfold times
    split <;> simp [h]
  · simp

def orderGe (n : ℕ) (x : Poly R) : Prop := ∀ k, size k < n → x k = 0

theorem orderGe.mul {m n : ℕ} {x y : Poly R} (hx : orderGe m x) (hy : orderGe n y) :
    orderGe (m+n) (x*y) := by
  intro t ht
  rw [mul_expand, Triplet.sum_apply]
  refine sum_eq_zero fun k _ => ?_
  rw [Triplet.sum_apply]
  refine sum_eq_zero fun l _ => ?_
  by_cases h : Disjoint (occ k) (occ l)
  · by_cases he : t = k ⊔ l
    · subst t
      rw [size_add h] at ht
      rcases lt_or_ge (size k) m with h'|h'
      · simp [hx _ h']
      · simp [hy l (by omega)]
    · simp [times,h,he]
  · simp [times,h]

theorem nilpotent_aux {x : Poly R} (h : x 0 = 0) (n : ℕ) : orderGe n (x ^ n) := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    rw [pow_succ]
    refine ih.mul (show orderGe 1 x from ?_)
    intro k hk
    exact (size_zero_iff k).mp (by omega) ▸ h

theorem nilpotent {x : Poly R} (h : x 0 = 0) : x ^ (Fintype.card R + 1) = 0 := by
  ext k
  exact nilpotent_aux h _ k (Nat.lt_succ_of_le (size_le k))

def reciprocal (x : Poly R) : Poly R := ∑ m ∈ range (Fintype.card R + 1), (1-x)^m

theorem reciprocal_mul {x : Poly R} (h : x 0 = 1) : reciprocal x * x = 1 := by
  have he := geom_sum_mul (1-x) (Fintype.card R + 1)
  rw [nilpotent (x := 1-x) (by simp [h]), show 1-x-1 = -x by ring, mul_neg,
      zero_sub, neg_inj] at he
  exact he

theorem mul_reciprocal {x : Poly R} (h : x 0 = 1) : x * reciprocal x = 1 := by
  rw [mul_comm, reciprocal_mul h]

theorem reciprocal_vac {x : Poly R} (h : x 0 = 1) : reciprocal x 0 = 1 := by
  have ht := congrArg (fun p : Poly R => p 0) (reciprocal_mul h)
  simpa [h] using ht

def total (x : Poly R) : ℝ := ∑ k, ‖x k‖

theorem total_nonneg (x : Poly R) : 0 ≤ total x := sum_nonneg fun _ _ => norm_nonneg _

@[simp] theorem total_zero : total (0 : Poly R) = 0 := by simp [total]

theorem total_eq_zero {x : Poly R} : total x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  ext k
  exact norm_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (s := univ)
    (f := fun i => ‖x i‖) (fun i _ => norm_nonneg _)).mp h k (mem_univ _))

@[simp] theorem total_one : total (1 : Poly R) = 1 := by simp [total, apply_ite norm]

@[simp] theorem total_ket (k : Key R) : total (ket k) = 1 := by simp [total, apply_ite norm]

@[simp] theorem total_neg (x : Poly R) : total (-x) = total x := by simp [total]

@[simp] theorem total_smul (c : ℂ) (x : Poly R) : total (c • x) = ‖c‖ * total x := by
  simp only [total, smul_apply, norm_mul, mul_sum]

theorem total_add (x y : Poly R) : total (x+y) ≤ total x + total y := by
  rw [total, total, total, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => norm_add_le _ _

theorem total_sub (x y : Poly R) : total (x-y) ≤ total x + total y := by
  simpa [sub_eq_add_neg] using total_add x (-y)

theorem total_sum {ι : Type*} (s : Finset ι) (f : ι → Poly R) :
    total (∑ k ∈ s, f k) ≤ ∑ k ∈ s, total (f k) := by
  simp only [total, Triplet.sum_apply]
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun _ _ => norm_sum_le _ _

theorem total_mul (x y : Poly R) : total (x*y) ≤ total x * total y := by
  rw [mul_expand]
  conv_rhs => unfold total; rw [sum_mul]
  refine (total_sum _ _).trans (sum_le_sum fun k _ => ?_)
  rw [mul_sum]
  refine (total_sum _ _).trans (sum_le_sum fun l _ => ?_)
  unfold times
  split <;> simp [mul_nonneg (norm_nonneg _) (norm_nonneg _)]

theorem coeff_le_total (x : Poly R) (k : Key R) : ‖x k‖ ≤ total x :=
  single_le_sum (f := fun i => ‖x i‖) (fun _ _ => norm_nonneg _) (mem_univ k)

end Bilayer.Triplet
