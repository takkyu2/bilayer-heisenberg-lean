module

public import Bilayer.Marker.Projected

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function Translation Spin Corner Paths

open Counted
variable {f : ℕ → ℝ}
variable {n : ℕ} {i j k : Rung n} {M : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u v A B r b t G K : ℝ}


/-- On three occupied sites the pencil of isolated bonds cannot apply at
    all three sites. This uses only symmetry and the absence of loops. -/
theorem odd_star (hm : M.card = 3) : ∃ i ∈ M, degree M i ≠ 1 := by
  by_contra! hh
  have h (i) (hi : i ∈ M) : ∃ j, links i ∩ M = {j} := card_eq_one.mp (hh i hi)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < M.card by omega)
  obtain ⟨j,hj⟩ := h i hi
  obtain ⟨e,hj'⟩ := mem_inter.mp (show j ∈ links i ∩ M by rw [hj]; simp)
  have hne := link_ne e
  obtain ⟨k,hk⟩ := h j hj'
  have : i = k := mem_singleton.mp (hk ▸ (mem_inter.mpr ⟨link_symm e,hi⟩ :
    i ∈ links j ∩ M) : i ∈ ({k} : Finset _))
  subst k
  have hcard : ((M.erase i).erase j).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hj'⟩),card_erase_of_mem hi,hm]
  obtain ⟨k,hkm⟩ := card_pos.mp (show 0 < ((M.erase i).erase j).card by omega)
  rw [mem_erase,mem_erase] at hkm
  obtain ⟨l,hl⟩ := h k hkm.2.2
  obtain ⟨f,hl'⟩ := mem_inter.mp (show l ∈ links k ∩ M by rw [hl]; simp)
  have hkl : l = i ∨ l = j ∨ l = k := by
    by_cases h₁ : l = i
    · exact Or.inl h₁
    by_cases h₂ : l = j
    · exact Or.inr (Or.inl h₂)
    obtain ⟨a,ha⟩ := card_eq_one.mp hcard
    have he : l ∈ (M.erase i).erase j :=
      mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨h₁,hl'⟩⟩
    rw [ha,mem_singleton] at he
    have hb : k ∈ (M.erase i).erase j :=
      mem_erase.mpr ⟨hkm.1,mem_erase.mpr hkm.2⟩
    rw [ha,mem_singleton] at hb
    exact Or.inr (Or.inr (he.trans hb.symm))
  have hs : k ∈ links l ∩ M := mem_inter.mpr ⟨link_symm f,hkm.2.2⟩
  rcases hkl with rfl|rfl|rfl
  · rw [hj,mem_singleton] at hs; exact hkm.1 hs
  · rw [hk,mem_singleton] at hs; exact hkm.2.1 hs
  · exact link_ne f rfl

end Bilayer.Triplet.Cluster.Marker
