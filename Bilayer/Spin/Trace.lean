module

public import Bilayer.Spin.Expansion

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Spin
open Function Translation

variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j : R} {D M : Finset R} {k l : Key R} {x y : Poly R}

/-! # The singlet tensor in the magnetic basis -/

theorem basis_slice (i : R) (k : Key R) (a : Color) :
    slice i a (vec k) = frame (k i) a • vec (update k i 0) := by
  ext l
  rw [slice_apply,Triplet.smul_apply,vec_apply,vec_apply,
    ← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ
      (fun r => frame (update k i 0 r) (l r)) (mem_univ i)]
  have he : ∏ r ∈ univ.erase i, frame (k r) (update l i a r) =
      ∏ r ∈ univ.erase i, frame (update k i 0 r) (l r) := by
    refine prod_congr rfl fun r hr => ?_
    simp [(mem_erase.mp hr).1]
  rw [he,update_self,update_self]
  split
  next h => simp [h,frame]
  next h =>
    have h₀ : frame 0 (l i) = 0 := by generalize l i = b at *; fin_cases b <;> simp_all [frame]
    rw [h₀,zero_mul,mul_zero]

omit [Fintype R] in
theorem write_update (hij : i ≠ j) (k : Key R) (a b : Color) :
    update (update k i a) j b = writePair k i j a b := by
  funext r
  by_cases hr : r = i <;> by_cases hs : r = j <;> simp_all [writePair]

theorem basis_trace (hij : i ≠ j) (k : Key R) :
    tracePair i j (vec k) = if cap (k i) (k j) then vec (writePair k i j 0 0) else 0 := by
  rw [trace_eq]
  simp only [basis_slice,map_smul,update_of_ne hij.symm,write_update hij,
    smul_smul,← sum_smul,signed]
  split <;> simp

theorem written_form (hij : i ≠ j) (k l : Key R) :
    form (tracePair i j (vec k)) (tracePair i j (vec l)) =
      if cap (k i) (k j) ∧ cap (l i) (l j) ∧
        writePair k i j 0 0 = writePair l i j 0 0 then 1 else 0 := by
  rw [basis_trace hij,basis_trace hij]
  split_ifs <;> simp_all [basis_form] <;> simp [form]

end Bilayer.Triplet.Cluster.Spin
