module

public import Bilayer.Marker.Pricing

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function


open Translation
variable {n : ℕ} {i j : Rung n} {M : Finset (Rung n)}
variable {C Y T : BellVec n} {z u v A B r b t : ℝ}

set_option maxHeartbeats 650000 in
theorem increase (hc : Control z u A B C) (hy : Profile Y r b)
    (hn : 0 < n) (hz : 0 < z) (hz' : z^2 ≤ 1/2) (hu : 0 ≤ u) (hu' : u ≤ 1/4)
    (hj : j ∈ links i) (hm : j ∉ M) (hi : Filled i T) (hj' : Clear j T) :
    total (remnant z u i j (trimmed M i j (C+Y)) T -
      remnant z u i j (trimmed M i j C) T) ≤
      (standard z u (A+(r-b)) (B+b) (degree M i) -
      Adjacent.freeGain z u (A+(r-b)) b (degree M i) -
      standard z u A B (degree M i)) * total T := by
  obtain ⟨p,h,hi₁,hb₁,hh,hb,hp⟩ := allowance hy hn hz hj hm
  have ha := hc.trimmed_single hn hz hu M hj
  rw [degree_insert hj hm] at ha
  have hs := single_change ha hi₁
  have he := (just_error hy z).trimmed_general hn hz le_rfl M (link_symm hj)
  simp [stake] at he
  have h₀ := single_change (hc.trimmed_general hn hz hu M (link_symm hj)) he
  rw [trimmed_swap,trimmed_swap M j i (C+Y)] at h₀
  have ht : Change (single j i (trimmed M i j C))
      (single j i (trimmed M i j (C+Y))) (singleMax z u A) (singleMax z u A+(r-b)) := h₀
  have hc' := hy.terminal hc
  have hx := growth_change hz (link_ne hj) hu hu' (trimmed_vac ..) (trimmed_vac ..)
    hs ht (both_change (hc.trimmed_joint hn hz M hj) hb₁)
    (hc.trimmed_iso M i j) (hc'.trimmed_iso M i j)
    (by rw [trimmed_swap]; exact hc.trimmed_iso ..)
    (by rw [trimmed_swap]; exact hc'.trimmed_iso ..) hi hj'
  rw [sub_mul]
  exact hx.2.trans (sub_le_sub
    (mul_le_mul_of_nonneg_right (raise_charge (B:=B) _ hz hz' ht.hi hh hb hp)
      (total_nonneg T)) le_rfl)

end Bilayer.Triplet.Cluster.Marker
