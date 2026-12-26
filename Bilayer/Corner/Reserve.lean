module

public import Bilayer.Corner.Move

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Corner
open Function Translation Spin


variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j f k : R} {x y : Poly R} {M : Finset R}
variable {z u A B : ℝ}

/-! # Removing part of the nearest-neighbour term -/

def reserve (z u : ℝ) (j : R) (S : Finset R) :=
  ∑ k ∈ S, deposit z u j k

variable {S : Finset R}

theorem deposit_iso (z u : ℝ) (h : i ≠ j) : Isotropic (deposit z u i j) := by
  constructor
  · rw [deposit,seed,pairOp,adjusted_eq,map_smul,paint_tilt,paint_edge h,paint_tilt,paint_one]
  intro a
  rw [deposit,seed,pairOp,adjusted_eq,map_smul,reflect_tilt,reflect_edge a h,reflect_tilt,reflect_one]

theorem reserve_iso (z u : ℝ) (hj : j ∉ S) :
    Isotropic (reserve z u j S) := by
  refine ⟨?_,fun b => ?_⟩ <;> rw [reserve,map_sum]
  · exact sum_congr rfl fun k hk => (deposit_iso z u (ne_of_mem_of_not_mem hk hj).symm).1
  exact sum_congr rfl fun k hk => (deposit_iso z u (ne_of_mem_of_not_mem hk hj).symm).2 b

theorem reserve_features (hz : 0 < z) (u : ℝ) (h : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) :
    Filled j (reserve z u j S) ∧ Clear i (reserve z u j S) := by
  constructor
  · rw [reserve,Filled,map_sum]
    exact sum_congr rfl fun k hk => by
      rw [deposit,map_smul,(seed_bounds hz (ne_of_mem_of_not_mem hk hj).symm).1]
  rw [reserve,Clear,map_sum]
  exact sum_eq_zero fun k hk => by
    rw [deposit,map_smul,hit_seed hz (ne_of_mem_of_not_mem hk hj).symm,
      ite_eq_right (not_or.mpr ⟨h,(ne_of_mem_of_not_mem hk hi).symm⟩),smul_zero]

theorem reserve_iso_add (z u : ℝ) (hj : j ∉ S) (hx : Isotropic x) :
    Isotropic (x + reserve z u j S) := by
  have hr := reserve_iso z u hj
  exact ⟨by rw [map_add,hx.1,hr.1],fun a => by rw [map_add,hx.2 a,hr.2 a]⟩

theorem inverse_part {a b a' b' : ℝ} {r s : Poly R}
    (hi : total (single i j x) ≤ a) (hj : total (single j i x) ≤ b)
    (hp : total (joint i j x + deposit z u i j) ≤ B)
    (hi' : total (single i j x + r) ≤ a') (hj' : total (single j i x + s) ≤ b') :
    total (localInverse i j x - deposit z u i j - r - s) ≤ 1+a'+b'+(B+a*b) := by
  have hM := (total_mul _ _).trans (mul_le_mul hi hj (total_nonneg _) ((total_nonneg _).trans hi))
  have he : localInverse i j x - deposit z u i j - r - s =
      (1 - (single i j x + r) - (single j i x + s)) +
      (single i j x * single j i x - (joint i j x + deposit z u i j)) := by
    rw [inverse_pair,reverseDouble]
    abel
  rw [he]
  refine (total_add _ _).trans (add_le_add ((total_sub _ _).trans ?_)
    ((total_sub _ _).trans ((add_le_add hM hp).trans_eq (add_comm _ _))))
  exact add_le_add ((total_sub _ _).trans (add_le_add total_one.le hi')) hj'

theorem inverse_small {a b : ℝ}
    (hi : total (single i j x) ≤ a) (hj : total (single j i x) ≤ b)
    (hp : total (joint i j x + deposit z u i j) ≤ B) :
    total (localInverse i j x - deposit z u i j - 1) ≤ loadPair a b B - 1 := by
  have hM := (total_mul _ _).trans (mul_le_mul hi hj (total_nonneg _) ((total_nonneg _).trans hi))
  have he : localInverse i j x - deposit z u i j - 1 =
      (-(single i j x + single j i x)) +
      (single i j x * single j i x - (joint i j x + deposit z u i j)) := by
    rw [inverse_pair,reverseDouble]
    abel
  rw [he]
  refine (total_add _ _).trans ?_
  rw [total_neg]
  exact (add_le_add ((total_add _ _).trans (add_le_add hi hj))
    ((total_sub _ _).trans (add_le_add hM hp))).trans_eq (by unfold loadPair; ring)

end Bilayer.Triplet.Cluster.Corner
