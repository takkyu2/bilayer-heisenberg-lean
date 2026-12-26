module

public import Bilayer.Paths.Closed

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Spin Corner


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # The part left on each directed edge -/

variable {v : ℝ}

def loss (v : ℝ) (M : Finset (Rung n)) (Y : BellVec n) (i j : Rung n) :=
  if i ∈ M then
    if j ∈ M then occupiedLoss v i j Y else vacantLoss v M i Y
  else 0

def carry (z u v : ℝ) (M : Finset (Rung n)) (Y : BellVec n) (i j : Rung n) :=
  keep u M Y i j + Corner.move z u M Y i j + route z v M Y i j

def billRest (z u v A B : ℝ) (M : Finset (Rung n)) (Y : BellVec n) (i j : Rung n) :=
  Spin.toll z u A B M Y i j - (Corner.fee u M Y i j + loss v M Y i j)

theorem remaining (hc : Refined z u v A B C)
    (hn : 0 < n) (hz : 0 < z) (hq : 2/9 ≤ q z) (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hj : j ∈ links i)
    (hy : Lies M Y) :
    total (bill z (raised u) i j (jet i j C) Y - (carry z u v M Y i j + carry z u v M Y j i)) ≤
      billRest z u v A B M Y i j + billRest z u v A B M Y j i := by
  have he : bill z (raised u) i j (jet i j C) Y = bill z (raised u) i j (trimmed M i j C) Y :=
    bill_prune hz (link_ne hj) (by simp) (by simp)
      (fun _ hk => hy.filled (mem_erase.mp (mem_erase.mp hk).2).2) _ _
  rw [he]
  unfold carry billRest
  rw [add_add_add_comm _ (route ..),add_add_add_comm (keep _ _ _ i j),sub_add_sub_comm,
    add_add_add_comm (Corner.fee ..),← sub_sub,← sub_sub _ (keep _ _ _ i j + keep _ _ _ j i),
    le_sub_iff_add_le]
  by_cases hi : i ∈ M
  · by_cases hj' : j ∈ M
    · simpa only [keep,Corner.move,Corner.fee,route,loss,ite_eq_left hi,ite_eq_left hj'] using occupied hc hn hz hu hj hy hi hj'
    simp only [keep,Corner.move,Corner.fee,route,loss,ite_eq_left hi,ite_eq_right hj',add_zero,sub_zero]
    rw [show Spin.toll z u A B M Y j i = 0 by simp [Spin.toll,hj'],add_zero]
    exact vacant hc hn hz hq hu hu' hv hj hy hi hj'
  by_cases hj' : j ∈ M
  · simp only [keep,Corner.move,Corner.fee,route,loss,ite_eq_left hj',ite_eq_right hi,add_zero,zero_add,sub_zero]
    rw [show Spin.toll z u A B M Y i j = 0 by simp [Spin.toll,hi],
      zero_add,bill_swap (link_ne hj),trimmed_swap]
    exact vacant hc hn hz hq hu hu' hv (link_symm hj) hy hj' hi
  simp only [keep,Corner.move,Corner.fee,route,loss,Spin.toll,ite_eq_right hi,ite_eq_right hj',add_zero,sub_zero,bill_eq,
    (pair_local hz i j).fluct_vanish (hy.clear hi) (hy.clear hj') _,
    show hit i Y = 0 from hy.clear hi,show hit j Y = 0 from hy.clear hj',
    smul_zero,sub_zero,total_zero,le_refl]

end Bilayer.Triplet.Cluster.Paths
