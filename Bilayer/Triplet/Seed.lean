module

public import Bilayer.Triplet.Frugal

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


variable {R : Type} [Fintype R] [DecidableEq R]

/-! # The contribution of a creation followed by its annihilation

The value 3/4 is independent of the diagonal rescaling. The direct
creation at any edge has support exactly its two rungs. -/

def seed (z : ℝ) (i j : R) : Poly R := pairOp z i j 1

variable {i j : R} {z : ℝ}

theorem seed_eq (hz : 0 < z) (h : i ≠ j) :
    seed z i j = ∑ a ∈ univ.erase (0:Color),
      amplitude z 0 a • ket (writePair 0 i j a a) := by
  simpa only [seed,ket_zero,Pi.zero_apply] using col_equal hz h (k:=0) rfl

theorem seed_bounds (hz : 0 < z) (h : i ≠ j) :
    Filled i (seed z i j) ∧ Filled j (seed z i j) ∧ total (seed z i j) ≤ 3/2*z^2 :=
  col_empty hz h (k:=0) rfl rfl

theorem hit_seed (hz : 0 < z) (h : i ≠ j) (l : R) :
    hit l (seed z i j) = if l = i ∨ l = j then seed z i j else 0 := by
  split
  next he =>
    rcases he with rfl | rfl
    · exact (seed_bounds hz h).1
    · exact (seed_bounds hz h).2.1
  next he =>
    push Not at he
    rw [seed_eq hz h,map_sum]
    refine sum_eq_zero fun a _ => ?_
    rw [map_smul,hit_ket,ite_eq_right,smul_zero]
    simp [mem_occ,writePair,he.1,he.2]

theorem seed_scalar (hz : 0 < z) {a : Color} (ha : a ≠ 0) :
    amplitude z 0 a * amplitude z a 0 = (1:ℂ)/4 := by
  have h : (z:ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  simp only [amplitude,factor,ha,↓reduceIte,Complex.ofReal_inv,
    Int.cast_mul,Int.cast_neg,one_pow]
  have h' : pol 0 = 1 := rfl
  rw [h',Int.cast_one]
  field_simp
  linear_combination 4 * sq_pol a

theorem seed_down (hz : 0 < z) (h : i ≠ j) :
    away i (pairOp z i j (seed z i j)) = (3/4:ℂ) • (1 : Poly R) := by
  rw [seed_eq hz h,map_sum,map_sum]
  calc
    _ = ∑ _ ∈ univ.erase (0:Color), (1/4:ℂ) • (1 : Poly R) := by
      refine sum_congr rfl fun a ha => ?_
      have ha' := (mem_erase.mp ha).1
      let k := writePair (0 : Key R) i j a a
      have hi : k i = a := by simp [k,writePair]
      have hj : k j = a := by simp [k,writePair,h.symm]
      rw [map_smul,map_smul,col_equal hz h (hi.trans hj.symm),hi,
        ← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm ha',mem_univ _⟩),map_add,map_sum]
      have h₀ : writePair k i j 0 0 = 0 := by
        funext l
        simp only [k,writePair,Pi.zero_apply]
        split_ifs <;> rfl
      rw [h₀,ket_zero,map_smul,away_one]
      rw [sum_eq_zero,add_zero,smul_smul,seed_scalar hz ha']
      intro b hb
      rw [away_eq,map_smul,hit_write_left,ite_eq_right (mem_erase.mp hb).1,sub_self]
    _ = _ := by
      rw [sum_const,card_erase_of_mem (mem_univ _),card_univ]
      rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
      congr 1
      norm_num [Color]

theorem seed_pull (hz : 0 < z) (h : i ≠ j) (e : Equiv.Perm R) :
    pull e (seed z i j) = seed z (e i) (e j) := by
  rw [seed_eq hz h,seed_eq hz (e.injective.ne h),map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_smul]
  congr 1
  have he : changeKey e (writePair (0 : Key R) (e i) (e j) a a) = writePair 0 i j a a := by
    ext l; simp [key_at,writePair]
  ext k
  rw [pull_apply,ket_apply,ket_apply,← he]
  simp

end Bilayer.Triplet
