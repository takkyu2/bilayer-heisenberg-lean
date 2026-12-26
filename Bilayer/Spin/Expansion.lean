module

public import Bilayer.Spin.Frame

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Spin
open Function Translation

variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j : R} {D M : Finset R} {k l : Key R} {x y : Poly R}

/-! # Resolving a colour tensor in the magnetic basis -/

omit [DecidableEq R] in
theorem vec_flip (k l : Key R) : conj (vec k l) = vec l k := by
  simp only [vec_apply,map_prod,symmetric]

theorem expand_vec (x : Poly R) : ∑ k, form (vec k) x • vec k = x := by
  ext l
  rw [sum_apply]
  simp only [form,Triplet.smul_apply,sum_mul]
  rw [sum_comm]
  have aux (m : Key R) :
      ∑ k, conj (vec k m) * x m * vec k l = (if l = m then 1 else 0) * x m := by
    rw [← basis_form,form,sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [vec_flip,vec_flip]
    ring
  simp [aux]

theorem parseval (x : Poly R) : ∑ k, ‖form (vec k) x‖^2 = amp x^2 := by
  rw [amp_sq_eq]
  conv_rhs => arg 1; lhs; rw [← expand_vec x]
  rw [form_sum_left,Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [form_smul_left,mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]

theorem outside_support (hx : Lies M x) (hne : occ k ≠ M) : form (vec k) x = 0 := by
  refine sum_eq_zero fun l _ => ?_
  by_cases h₁ : vec k l = 0
  · simp [h₁]
  have h₂ : x l = 0 := by
    by_contra hc
    exact hne ((basis_lies k l h₁).symm.trans (hx l hc))
  simp [h₂]

theorem transposed (hij : i ≠ j) (k : Key R) :
    pull (Equiv.swap i j) (vec k) = vec (writePair k i j (k j) (k i)) := by
  ext l
  rw [pull_apply,vec_apply,vec_apply]
  refine Fintype.prod_equiv (Equiv.swap i j) _ _ fun a => ?_
  by_cases h : a = i
  · simp [key_at,h,writePair,hij.symm]
  by_cases h' : a = j
  · simp [key_at,h',writePair]
  simp [key_at,Equiv.swap_apply_of_ne_of_ne h h',writePair,h,h']

end Bilayer.Triplet.Cluster.Spin
