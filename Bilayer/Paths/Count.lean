module

public import Bilayer.Paths.Geometry

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Spin Corner


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # Counting the two families even at side length four -/

theorem free_count (hn : 0 < n) (hj : j ∈ M) (i : Rung n) :
    freeCount (degree M i) ≤ ((first i j \ M).card:ℝ) + (second i j \ M).card := by
  have h : j ∉ links i \ M := by simp [hj]
  have hp := erased_counts _ h i
  have he (s : Finset (Rung n)) (l : Rung n) :
      s.erase l \ M = (s \ M).erase l := by ext; simp [and_assoc]
  rw [second,first,he,he,he,freeCount]
  rw [erase_eq_of_notMem h,free_number hn] at hp ⊢
  rw [show 4-(degree M i:ℝ)-1=3-degree M i by ring] at hp
  exact hp

theorem busy_count (hj : j ∉ M) (i : Rung n) :
    busyCount (degree M i) ≤ ((first i j ∩ M).card:ℝ) + (second i j ∩ M).card := by
  have h : j ∉ links i ∩ M := by simp [hj]
  have hp := erased_counts _ h i
  rw [second,first,erase_inter,erase_inter,erase_inter,busyCount,degree]
  rw [erase_eq_of_notMem h] at hp ⊢
  exact hp

theorem degree_aux (hn : 0 < n) (M : Finset (Rung n)) (i : Rung n) :
    0 ≤ freeCount (degree M i) :=
  add_nonneg (sub_nonneg.mpr (by exact_mod_cast degree_le hn M i)) (le_max_right _ _)

theorem primary_subset (i j : Rung n) : first i j ⊆ links i := erase_subset _ _

theorem other_subset (i j : Rung n) : second i j ⊆ links i :=
  (erase_subset ..).trans (primary_subset _ _)

end Bilayer.Triplet.Cluster.Paths
