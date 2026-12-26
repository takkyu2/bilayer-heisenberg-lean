module

public import Bilayer.Spin.Schur

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Spin
open Function Translation

variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j : R} {D M : Finset R} {k l : Key R} {x y : Poly R}

/-! # Local matrix to be compared with the weighted positive vector

For a root and an occupied neighbour we use 2 I + 3 Q − 2 P.
The diagonal shift is removed in the final form inequality.
-/

def bond (i j : R) (x y : Poly R) :=
  2 * form x y + 3 * form (tracePair i j x) (tracePair i j y) -
    2 * form (pull (Equiv.swap i j) x) y

def entry (i j : R) (k l : Key R) := bond i j (vec k) (vec l)

theorem swap_adjoint (i j : R) (x y : Poly R) :
    form (pull (Equiv.swap i j) x) y = form x (pull (Equiv.swap i j) y) := by
  unfold form
  refine Fintype.sum_equiv (changeKey (Equiv.swap i j)) _ _ fun k => ?_
  simp only [pull_apply]
  have h : changeKey (Equiv.swap i j) (changeKey (Equiv.swap i j) k) = k := by
    funext r
    simp [key_at]
  rw [h]

theorem entry_symm (i j : R) (k l : Key R) : ‖entry i j k l‖ = ‖entry i j l k‖ := by
  have e : entry i j k l = conj (entry i j l k) := by
    simp only [entry,bond,map_sub,map_add,map_mul,map_ofNat]
    rw [form_comm (vec k) (vec l),
      form_comm (tracePair i j (vec k)) (tracePair i j (vec l)),swap_adjoint,
      form_comm (vec k) (pull (Equiv.swap i j) (vec l))]
  rw [e,RCLike.norm_conj]

theorem bond_vec (i j : R) (x : Poly R) :
    bond i j x x =
      ∑ k, ∑ l, conj (form (vec k) x) * form (vec l) x * entry i j k l := by
  conv_lhs => rw [← expand_vec x]
  simp only [bond,entry,map_sum,map_smul,form_sum_left,form_sum_right,
    form_smul_left,form_smul_right,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

def pairSize (a b c e : Color) : ℤ :=
  (if a = c ∧ b = e then 2 else 0) +
  (if cap a b ∧ cap c e then 3 else 0) -
  (if b = c ∧ a = e then 2 else 0)

theorem entry_formula (hij : i ≠ j) (k l : Key R) :
    entry i j k l = if writePair k i j 0 0 = writePair l i j 0 0 then
        (pairSize (k i) (k j) (l i) (l j):ℂ) else 0 := by
  have he (a b : Color) : writePair k i j a b = l ↔
      a = l i ∧ b = l j ∧ writePair k i j 0 0 = writePair l i j 0 0 := by
    constructor
    · rintro rfl
      refine ⟨by simp [writePair],by simp [writePair,hij.symm],?_⟩
      funext r
      simp [writePair]; split_ifs <;> rfl
    rintro ⟨rfl,rfl,h⟩
    funext r
    by_cases hi : r = i
    · simp [hi,writePair]
    by_cases hj : r = j
    · simp [hj,writePair,hij.symm]
    simpa [writePair,hi,hj] using congrFun h r
  have hself : writePair k i j (k i) (k j) = k := by
    funext a
    by_cases ha : a = i <;> by_cases hb : a = j <;> simp_all [writePair]
  have hk := he (k i) (k j)
  rw [hself] at hk
  rw [entry,bond,written_form hij,transposed hij,basis_form,basis_form]
  simp only [he,hk,pairSize]
  by_cases hm : writePair k i j 0 0 = writePair l i j 0 0
  · simp only [hm,and_true,↓reduceIte,Int.cast_sub,Int.cast_add,apply_ite Int.cast,Int.cast_ofNat,
      Int.cast_zero,mul_ite,mul_one,mul_zero]
  simp [hm]

end Bilayer.Triplet.Cluster.Spin
