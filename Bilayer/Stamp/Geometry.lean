module

public import Bilayer.Stamp.Actual
public import Bilayer.Stamp.Price

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


open Translation
variable {n m : ℕ} {i j r : Rung n} {M : Finset (Rung n)}
variable {α : Cell → Option (Rung n)} {L K : List ℕ}

def Covers (α : Cell → Option (Rung n)) (L : List ℕ) (i j : Rung n) : Prop :=
  ∀ k ∈ links i, k ≠ j → ∃ a ∈ L, α (pt a) = some k

def occupied (α : Cell → Option (Rung n)) (L : List ℕ) (D : Finset (Option (Rung n))) :=
  L.toFinset.filter fun a => α (pt a) ∈ D

def discard (M : Finset (Rung n)) (i j : Rung n) := ((M.erase i).erase j).image some

theorem Covers.size (ha : Covers α L i j) (hj : j ∉ M) :
    degree M i ≤ (occupied α L (discard M i j)).card := by
  have he : (links i ∩ M).image some ⊆
      (occupied α L (discard M i j)).image (fun a => α (pt a)) := by
    intro _ h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    obtain ⟨hk,hm⟩ := mem_inter.mp hk
    have hne : k ≠ j := ne_of_mem_of_not_mem hm hj
    obtain ⟨a,hal,he⟩ := ha k hk hne
    refine mem_image.mpr ⟨a,mem_filter.mpr ⟨List.mem_toFinset.mpr hal,?_⟩,he⟩
    rw [he]
    exact mem_image.mpr ⟨k,mem_erase.mpr ⟨hne,mem_erase.mpr ⟨(link_ne hk).symm,hm⟩⟩,rfl⟩
  have hh := card_le_card he
  rw [card_image_of_injective _ (Option.some_injective _)] at hh
  exact hh.trans card_image_le

theorem Covers.more (ha : Covers α K j i) (M : Finset (Rung n)) :
    (Corner.outside M i j ∩ M).card ≤ (occupied α K (discard M i j)).card := by
  have he : (Corner.outside M i j ∩ M).image some ⊆
      (occupied α K (discard M i j)).image (fun a => α (pt a)) := by
    intro _ h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    obtain ⟨hk,hm⟩ := mem_inter.mp hk
    have hn := (mem_erase.mp hk).1
    have hh := Corner.targets_link j inter_subset_left hk
    obtain ⟨a,hal,he⟩ := ha k hh hn
    refine mem_image.mpr ⟨a,mem_filter.mpr ⟨List.mem_toFinset.mpr hal,?_⟩,he⟩
    rw [he]
    exact mem_image.mpr ⟨k,mem_erase.mpr ⟨(link_ne hh).symm,mem_erase.mpr ⟨hn,hm⟩⟩,rfl⟩
  have hh := card_le_card he
  rw [card_image_of_injective _ (Option.some_injective _)] at hh
  exact hh.trans card_image_le
end Bilayer.Triplet.Cluster.Stamp
