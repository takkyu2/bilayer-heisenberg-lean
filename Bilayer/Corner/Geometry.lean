module

public import Bilayer.Corner.Select

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Corner
open Function Translation Spin


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # Translates of occupied and unoccupied neighbours -/

def diag (i j f : Rung n) := j - i + f

def targets (i j : Rung n) (D : Finset (Rung n)) :=
  (D.image (diag i j)).erase i

variable {D : Finset (Rung n)}

theorem diag_swap (i j f : Rung n) : diag i j f = diag i f j := by unfold diag; abel

theorem diag_inj (i j : Rung n) : Injective (diag i j) :=
  fun _ _ h => add_left_cancel h

theorem diag_link (j : Rung n) (hf : f ∈ links i) : diag i j f ∈ links j := by
  obtain ⟨⟨a,_|_⟩,_,rfl⟩ := mem_image.mp hf
  · change j-i+(i-lattice n a) ∈ links j
    rw [← add_sub_assoc,sub_add_cancel]
    exact mem_image.mpr ⟨(a,false),mem_univ _,rfl⟩
  change j-i+(i+lattice n a) ∈ links j
  rw [← add_assoc,sub_add_cancel]
  exact link_add _ _

theorem targets_link (j : Rung n) (hD : D ⊆ links i) : targets i j D ⊆ links j := by
  intro k hk
  obtain ⟨f,hf,rfl⟩ := mem_image.mp (mem_erase.mp hk).2
  exact diag_link j (hD hf)

theorem spare (j : Rung n) (M : Finset (Rung n)) (hD : D ⊆ links i) :
    targets i j D \ M ⊆ links j \ insert i M := by
  intro k hk
  obtain ⟨ht,hm⟩ := Finset.mem_sdiff.mp hk
  exact Finset.mem_sdiff.mpr ⟨targets_link j hD ht,by simp [(mem_erase.mp ht).1,hm]⟩

theorem blocked (M : Finset (Rung n)) (hi : i ∈ links j) (hD : D ⊆ links i) :
    ((targets i j D ∩ M).card:ℝ) + 1 ≤ degree (insert i M) j := by
  have he : insert i (targets i j D ∩ M) ⊆ links j ∩ insert i M := by
    intro l hl
    rcases mem_insert.mp hl with rfl|h
    · exact mem_inter.mpr ⟨hi,mem_insert_self _ _⟩
    exact mem_inter.mpr ⟨targets_link j hD (mem_inter.mp h).1,
      mem_insert_of_mem (mem_inter.mp h).2⟩
  have ht := card_le_card he
  rw [card_insert_of_notMem (by simp [targets])] at ht
  unfold degree
  exact_mod_cast ht

theorem targets_size (hn : 0 < n) (M : Finset (Rung n)) (i j : Rung n) :
    (3:ℝ) - degree M i ≤ ((targets i j (links i \ M)).card:ℝ) := by
  have he : (links i \ M).card = 4 - degree M i := by
    rw [card_sdiff,link_count hn,inter_comm,degree]
  have hq := card_le_card (show (links i \ M).image (diag i j) ⊆
      insert i (targets i j (links i \ M)) from by simp [targets,subset_insert])
  rw [card_image_of_injective _ (diag_inj i j),he] at hq
  have h' := hq.trans (card_insert_le ..)
  have hh : 3 ≤ (targets i j (links i \ M)).card + degree M i := by omega
  rw [sub_le_iff_le_add]
  exact_mod_cast hh

end Bilayer.Triplet.Cluster.Corner
