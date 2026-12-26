module

public import Bilayer.Corner.Account

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Corner
open Function Translation Spin


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # Accounting on each undirected edge -/

def kept (z u : ℝ) (M : Finset (Rung n)) (Y : BellVec n) (i j : Rung n) :=
  keep u M Y i j + move z u M Y i j

def tally (z u A B : ℝ) (M : Finset (Rung n)) (Y : BellVec n) (i j : Rung n) :=
  Spin.toll z u A B M Y i j - fee u M Y i j

theorem without_kept (hc : Control z u A B C)
    (hn : 0 < n) (hz : 0 < z) (hq : 2/9 ≤ q z) (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hj : j ∈ links i)
    (hy : Lies M Y) :
    total (bill z (raised u) i j (jet i j C) Y - (kept z u M Y i j + kept z u M Y j i)) ≤
      tally z u A B M Y i j + tally z u A B M Y j i := by
  have he : bill z (raised u) i j (jet i j C) Y = bill z (raised u) i j (trimmed M i j C) Y :=
    bill_prune hz (link_ne hj) (by simp) (by simp)
      (fun _ hk => hy.filled (mem_erase.mp (mem_erase.mp hk).2).2) _ _
  rw [he]
  unfold kept tally
  rw [add_add_add_comm (keep _ _ _ i j),sub_add_sub_comm,← sub_sub,le_sub_iff_add_le]
  by_cases hi : i ∈ M
  · by_cases hj' : j ∈ M
    · simpa only [keep,move,fee,ite_eq_left hi,ite_eq_left hj'] using both_charge hc hn hz hu hj hy hi hj'
    simp only [keep,move,fee,ite_eq_left hi,ite_eq_right hj',add_zero,sub_zero]
    rw [show Spin.toll z u A B M Y j i = 0 by simp [Spin.toll,hj'],add_zero]
    exact one_charge hc hn hz hq hu hu' hj hy hi hj'
  by_cases hj' : j ∈ M
  · simp only [keep,move,fee,ite_eq_left hj',ite_eq_right hi,add_zero,zero_add,sub_zero]
    rw [show Spin.toll z u A B M Y i j = 0 by simp [Spin.toll,hi],
      zero_add,bill_swap (link_ne hj),trimmed_swap]
    exact one_charge hc hn hz hq hu hu' (link_symm hj) hy hj' hi
  simp only [keep,move,fee,Spin.toll,ite_eq_right hi,ite_eq_right hj',add_zero,sub_zero,bill_eq,
    (pair_local hz i j).fluct_vanish (hy.clear hi) (hy.clear hj') _,
    show hit i Y = 0 from hy.clear hi,show hit j Y = 0 from hy.clear hj',
    smul_zero,sub_zero,total_zero,le_refl]

end Bilayer.Triplet.Cluster.Corner
