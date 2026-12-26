module

public import Bilayer.Paths.Count

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Spin Corner


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # Direct hops and two-step transfers together -/

variable {v : ℝ} {T : Finset (Rung n)}

def share (M : Finset (Rung n)) (i : Rung n) (Y : BellVec n) :=
  ∑ k ∈ links i \ M, piece i k Y

def benefit (v : ℝ) (i j : Rung n) (Y : BellVec n) :=
  bonus v (total (tracePair i j Y)) (total Y)

theorem single_side (hz : 0 < z) (hv : 0 ≤ v) (hv' : v ≤ 1/32) (hy : Lies M Y)
    (hi : i ∈ M) (hj : j ∈ M) (hij : i ≠ j) (ht : T ⊆ links i) :
    total (shiftIn z v i j T M Y - share M i Y) + (T \ M).card * benefit v i j Y ≤
      ((links i \ M).card:ℝ) * (total Y / 16) := by
  let F := links i \ M
  let G := T \ M
  let V := fun k => innerPart z i j (deposit z v j k) Y
  have hs : G ⊆ F := fun k hk => Finset.mem_sdiff.mpr
    ⟨ht (Finset.mem_sdiff.mp hk).1,(Finset.mem_sdiff.mp hk).2⟩
  have he : shiftIn z v i j T M Y = ∑ k ∈ F, if k ∈ G then V k else 0 := by
    rw [sum_ite_mem,inter_eq_right.mpr hs,shiftIn,reserve,innerPart,sum_mul]
    rfl
  have hr : ((T \ M).card:ℝ) * benefit v i j Y =
      ∑ k ∈ F, if k ∈ G then benefit v i j Y else 0 := by
    rw [sum_ite_mem,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul]
  rw [he,hr,share,← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
  refine (add_le_add_left (total_sum _ _) _).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  split_ifs with h
  · exact opposite hz hv hv' hy hi hj hij (Finset.mem_sdiff.mp hk).2
  rw [zero_sub,total_neg,add_zero,piece_total]

theorem share_total (M : Finset (Rung n)) (i : Rung n) (Y : BellVec n) :
    total (share M i Y) ≤ ((links i \ M).card : ℝ) * (total Y/16) := by
  rw [share,← nsmul_eq_mul,← sum_const]
  exact (total_sum _ _).trans (sum_le_sum fun k _ => (piece_total _ k _).le)

end Bilayer.Triplet.Cluster.Paths
