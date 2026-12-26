module

public import Bilayer.Paths.Fixed

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Spin Corner


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # The subtracted term stays fixed on every comparison radius -/
variable {v r b t : ℝ}

theorem Refined.enlarge {a' b' : ℝ} (hc : Refined z u v A B C)
    (ha : A ≤ a') (hb : B ≤ b') : Refined z u v a' b' C :=
  ⟨Diagram.enlarge hc.1 ha hb,fun i j hj => (hc.2 i j hj).trans (sub_le_sub ha le_rfl)⟩

theorem Refined.control (hc : Refined z u v A B C) (hy : Profile Y r b) (ht : 0 ≤ t) :
    Refined z u v (A+t*(r-b)) (B+t*b) (C + (t:ℂ) • Y) := by
  refine ⟨hy.control hc.1 ht,?_⟩
  intro i j hj
  have he : total (away i (hit j Y)) = r-b := by
    rw [← hy.2.1 j,total_split i (hit j Y),hy.2.2 j i (link_symm hj),add_sub_cancel_right]
  rw [add_right_comm,map_add (hit j),map_smul (hit j),map_add (away i),map_smul (away i),add_right_comm]
  refine (total_add _ _).trans ?_
  rw [total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,he]
  linarith only [hc.2 i j hj]

theorem Refined.terminal (hc : Refined z u v A B C) (hy : Profile Y r b) :
    Refined z u v (A+(r-b)) (B+b) (C+Y) := by
  simpa only [one_mul,Complex.ofReal_one,one_smul] using hc.control hy (show (0:ℝ) ≤ 1 by norm_num)

end Bilayer.Triplet.Cluster.Paths
