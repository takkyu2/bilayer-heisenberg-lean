module

public import Bilayer.Cluster.Tensor

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

variable {R : Type} [Fintype R] [DecidableEq R]

/-! # The sum of the colour norms over spatial supports -/

def slab (M : Finset R) : Op R where
  toFun x := ⟨fun k => if occ k = M then x k else 0⟩
  map_add' x y := by ext k; by_cases he : occ k = M <;> simp [he]
  map_smul' a x := by ext k; by_cases he : occ k = M <;> simp [he]

def total (x : Poly R) : ℝ := ∑ M : Finset R, amp (slab M x)

variable {M N : Finset R} {x y : Poly R}

theorem slab_apply (M : Finset R) (x : Poly R) (k : Key R) :
    slab M x k = if occ k = M then x k else 0 := rfl

theorem lies_slab (M : Finset R) (x : Poly R) : Lies M (slab M x) := by
  intro k hk
  by_contra hn
  simp [slab_apply,hn] at hk

theorem sum_slab (x : Poly R) : (∑ M : Finset R, slab M x) = x := by
  ext k
  simp [slab_apply]

theorem Lies.slab_eq (h : Lies M x) (N : Finset R) :
    slab N x = if M = N then x else 0 := by
  ext k
  rw [slab_apply]
  by_cases e : x k = 0
  · split_ifs <;> simp [e]
  rw [h k e]
  split <;> rfl

theorem Lies.total (h : Lies M x) : total x = amp x := by
  simp [Cluster.total,h.slab_eq,apply_ite amp]

theorem total_nonneg (x : Poly R) : 0 ≤ total x := sum_nonneg fun _ _ => amp_nonneg _

@[simp] theorem total_zero : total (0 : Poly R) = 0 := by simp [total]

theorem total_eq_zero : total x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_,by rintro rfl; exact total_zero⟩
  rw [← sum_slab x]
  refine sum_eq_zero fun M _ => amp_eq_zero.mp (le_antisymm ?_ (amp_nonneg _))
  exact (single_le_sum (f := fun M => amp (slab M x)) (fun _ _ => amp_nonneg _) (mem_univ M)).trans_eq h

@[simp] theorem total_ket (k : Key R) : total (ket k) = 1 := (lies_ket k).total.trans (amp_ket k)

@[simp] theorem total_one : total (1 : Poly R) = 1 := total_ket 0

@[simp] theorem total_smul (c : ℂ) (x : Poly R) : total (c • x) = ‖c‖ * total x := by
  simp [total,amp_smul,mul_sum]

@[simp] theorem total_neg (x : Poly R) : total (-x) = total x := by
  simpa using total_smul (-1) x

theorem total_add (x y : Poly R) : total (x+y) ≤ total x + total y := by
  unfold total
  rw [← sum_add_distrib]
  exact sum_le_sum fun M _ => by rw [map_add]; exact amp_add _ _

theorem total_sub (x y : Poly R) : total (x-y) ≤ total x + total y := by
  simpa only [sub_eq_add_neg,total_neg] using total_add x (-y)

theorem total_sum {ι : Type*} (s : Finset ι) (f : ι → Poly R) :
    total (∑ i ∈ s, f i) ≤ ∑ i ∈ s, total (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (total_add _ _).trans (add_le_add le_rfl ih)

theorem sum_total_slab (x : Poly R) : (∑ M, total (slab M x)) = total x := by
  exact sum_congr rfl fun M _ => (lies_slab M x).total

theorem total_mul (x y : Poly R) : total (x*y) ≤ total x * total y := by
  conv_lhs => rw [← sum_slab x,← sum_slab y,sum_mul]
  conv_rhs => unfold total; rw [sum_mul]
  refine (total_sum _ _).trans (sum_le_sum fun M _ => ?_)
  rw [mul_sum,mul_sum]
  refine (total_sum _ _).trans (sum_le_sum fun N _ => ?_)
  have hx := lies_slab M x
  have hy := lies_slab N y
  by_cases hd : Disjoint M N
  · exact ((hx.mul hy).total.trans (amp_mul hx hy hd)).le
  rw [hx.mul_zero hy hd,total_zero]
  exact mul_nonneg (amp_nonneg _) (amp_nonneg _)

theorem total_columns (W : Op R) (x : Poly R) {c : ℝ}
    (h : ∀ M : Finset R, total (W (slab M x)) ≤ c * total (slab M x)) :
    total (W x) ≤ c * total x := by
  conv_lhs => rw [← sum_slab x,map_sum]
  conv_rhs => rw [← sum_total_slab x,mul_sum]
  exact (total_sum _ _).trans (sum_le_sum fun M _ => h M)

end Bilayer.Triplet.Cluster
