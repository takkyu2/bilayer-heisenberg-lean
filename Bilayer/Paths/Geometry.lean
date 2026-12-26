module

public import Bilayer.Paths.Share

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Spin Corner


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # Paths through a specified neighbour and their exchanged paths -/

def acrossSite (i j : Rung n) := i+i-j

def first (i j : Rung n) := (links i).erase j
def second (i j : Rung n) := (first i j).erase (acrossSite i j)

theorem cross_here (hj : j ∈ links i) : acrossSite i j ∈ links i := by
  obtain ⟨⟨a,_|_⟩,_,rfl⟩ := mem_image.mp hj
  · change i+i-(i-lattice n a) ∈ links i
    rw [show i+i-(i-lattice n a) = i+lattice n a by abel]
    exact link_add i a
  change i+i-(i+lattice n a) ∈ links i
  rw [show i+i-(i+lattice n a) = i-lattice n a by abel]
  exact mem_image.mpr ⟨(a,false),mem_univ _,rfl⟩

theorem cross_not (hn : 0 < n) (hj : j ∈ links i) : acrossSite i j ≠ j := by
  obtain ⟨⟨a,_|_⟩,_,rfl⟩ := mem_image.mp hj
  · change i+i-(i-lattice n a) ≠ i-lattice n a
    rw [show i+i-(i-lattice n a) = i+lattice n a by abel]
    exact fun h => (by decide : true ≠ false) (congrArg Prod.snd
      (show (a,true)=(a,false) from contact_inj hn i h))
  change i+i-(i+lattice n a) ≠ i+lattice n a
  rw [show i+i-(i+lattice n a) = i-lattice n a by abel]
  exact fun h => (by decide : true ≠ false) (congrArg Prod.snd
    (show (a,true)=(a,false) from contact_inj hn i h.symm))

theorem counts (hn : 0 < n) (hj : j ∈ links i) :
    (first i j).card = 3 ∧ (second i j).card = 2 := by
  have h : acrossSite i j ∈ first i j := mem_erase.mpr ⟨cross_not hn hj,cross_here hj⟩
  rw [second,card_erase_of_mem h,first,card_erase_of_mem hj,link_count hn]
  decide

theorem free_number (hn : 0 < n) (M : Finset (Rung n)) (i : Rung n) :
    ((links i \ M).card:ℝ) = 4-degree M i := by
  have h : (links i \ M).card = 4 - degree M i := by
    rw [card_sdiff,link_count hn,inter_comm,degree]
  rw [h,Nat.cast_sub (degree_le hn M i)]
  norm_num

theorem erase_lower (N : Finset (Rung n)) (k : Rung n) :
    ((N.erase k).card:ℝ) + 1 ≥ N.card := by
  exact_mod_cast (show N.card ≤ (N.erase k).card+1 by
    by_cases h : k ∈ N
    · rw [card_erase_of_mem h]; omega
    rw [erase_eq_of_notMem h]; omega)

def freeCount (d : ℕ) := (4-(d:ℝ)) + max (3-(d:ℝ)) 0
def busyCount (d : ℕ) := (d:ℝ) + max ((d:ℝ)-1) 0

theorem erased_counts (N : Finset (Rung n)) (h : j ∉ N) (i : Rung n) :
    (N.erase j).card + max ((N.card:ℝ)-1) 0 ≤
      ((N.erase j).card:ℝ) + ((N.erase j).erase (acrossSite i j)).card := by
  rw [erase_eq_of_notMem h]
  gcongr
  exact max_le (by linarith [erase_lower N (acrossSite i j)]) (by positivity)

end Bilayer.Triplet.Cluster.Paths
