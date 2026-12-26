module

public import Bilayer.Paths.Packet

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Spin Corner Diagram


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # Rewriting the non-returning walks as a sum of two-step bonds -/

def spokes (z : ℝ) (j : Rung n) :=
  ∑ i ∈ links j, ∑ k ∈ links i, cord z j k

theorem packet_eq (hz : 0 < z) (t : ℝ) (j : Rung n) :
    -packet z (1152*t^2) j (walks j) = (t:ℂ)^2 • (288:ℂ) • spokes z j := by
  rw [packet,walks,sum_biUnion (branches j),← sum_neg_distrib,spokes,smul_sum,smul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [branch,sum_image (fun _ _ _ _ he => congrArg Prod.snd he),← sum_neg_distrib,first,
    ← sum_erase_add _ (cord z j) (link_symm hi),cord_self,add_zero,smul_sum,smul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [deposit,cord_seed hz (mem_erase.mp hk).1.symm,← neg_smul,smul_smul,smul_smul]
  push_cast
  congr 1
  ring

theorem pull_spokes (hn : 0 < n) (hz : 0 < z) (j : Rung n) :
    pull (Equiv.addLeft j) (spokes z 0) = spokes z j := by
  simp only [spokes,sum_links hn,map_sum,map_add,pull_cord hz,Equiv.coe_addLeft,
    zero_add,add_zero,← add_assoc,← add_sub_assoc]

theorem from_origin {t : ℝ} (hz : 0 < z) (hn : 0 < n)
    (h : hit 0 (copies n C) = (t:ℂ)^2 • (288:ℂ) • spokes z 0) (j : Rung n) :
    hit j (copies n C) = -packet z (1152*t^2) j (walks j) := by
  have he := congrArg (pull (Equiv.addLeft j)) h
  rw [pull_hit,copies_trans,map_smul,map_smul,pull_spokes hn hz,show Equiv.addLeft j 0 = j by simp] at he
  exact he.trans (packet_eq hz t j).symm

end Bilayer.Triplet.Cluster.Paths
