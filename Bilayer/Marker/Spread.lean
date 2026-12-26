module

public import Bilayer.Marker.Increase
public import Bilayer.Adjacent.Trim

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function


open Translation
variable {n : ℕ} {i j : Rung n} {M : Finset (Rung n)}
variable {C Y T : BellVec n} {z u v A B r b t : ℝ}

/-! # Simultaneous directional control for a perturbation -/

theorem rescale (h : Profile Y r b) (ht : 0 ≤ t) :
    Profile ((t:ℂ) • Y) (t*r) (t*b) := by
  refine ⟨⟨by rw [map_smul,h.1.1],fun a => by rw [map_smul,h.1.2]⟩,fun i => ?_,fun i j hj => ?_⟩
  · rw [map_smul,total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,h.2.1]
  rw [map_smul,map_smul,total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,h.2.2 _ _ hj]

theorem just_error (h : Profile Y r b) (z : ℝ) : Control z 0 (r-b) b Y := by
  refine ⟨h.1,fun i j hj => ?_⟩
  rw [show source z 0 n = 0 by simp [source,deposit],add_zero]
  refine ⟨?_,(h.2.2 i j hj).le⟩
  rw [← h.2.1 i,total_split j (hit i Y),h.2.2 i j hj,add_sub_cancel_right]

theorem portion (hy : Profile Y r b) (hn : 0 < n) (hz : 0 < z)
    (hj : j ∈ links i) (hm : j ∉ M) (hd : degree M i ≠ 0) :
    total (single i j (trimmed M i j Y)) +
      total (joint i j (trimmed M i j Y)) ≤ r-b := by
  have he := Adjacent.single_joint (M:=M) (just_error hy z) hn hz le_rfl hj
    (by rw [degree_insert hj hm]; omega)
  simpa [room,stake,deposit] using he

theorem single_change (hs : total (single i j (trimmed M i j C)) ≤ A)
    {p : ℝ} (hp : total (single i j (trimmed M i j Y)) ≤ p) :
    Change (single i j (trimmed M i j C)) (single i j (trimmed M i j (C+Y))) A (A+p) := by
  refine ⟨hs,?_⟩
  simpa only [trimmed,single_jet,map_add,add_sub_cancel_left] using hp

theorem both_change (hs : total (both z u i j (trimmed M i j C)) ≤ B)
    {p : ℝ} (hp : total (joint i j (trimmed M i j Y)) ≤ p) :
    Change (both z u i j (trimmed M i j C)) (both z u i j (trimmed M i j (C+Y))) B (B+p) := by
  refine ⟨hs,?_⟩
  simpa only [trimmed,both,joint_jet,map_add,add_sub_add_right_eq_sub,add_sub_cancel_left] using hp

end Bilayer.Triplet.Cluster.Marker
