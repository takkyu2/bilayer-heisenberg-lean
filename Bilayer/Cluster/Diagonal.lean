module

public import Bilayer.Cluster.Reference

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

open Translation

variable {n : ℕ} {z u A B : ℝ} {i j : Rung n} {M : Finset (Rung n)}

/-! # The on-bond part of the pair residual -/

theorem pull_metric (h : i ≠ j) : pull (Equiv.swap i j) (metric i j) = metric i j := by
  simp only [metric,map_sum,map_smul,pull_mul,trade_tile h]
  exact sum_congr rfl fun a _ => by
    rw [Equiv.swap_comm,trade_tile h.symm,mul_comm]

theorem scatt_metric (h : i ≠ j) : scatt i j (metric i j) = (-2:ℂ) • metric i j := by
  have he := trace_metric h (clear_one _) (clear_one _)
  rw [mul_one] at he
  rw [scatt_apply,pull_metric h,he,mul_smul_comm,mul_one]
  module

theorem deposit_diagonal (hz : 0 < z) (u : ℝ) (h : i ≠ j) :
    hit i (pairOp z i j (deposit z u i j)) = -deposit z u i j := by
  have hm : Lies {i,j} (deposit z u i j) := by
    rw [deposit,seed_metric hz h]; exact ((lies_metric _ _).smul _).smul _
  rw [pair_hit hz h (hm.filled (by simp)) (hm.filled (by simp)),deposit,seed_metric hz h,
    map_smul,map_smul,scatt_metric h]
  module

def onBond (z u : ℝ) (i j : Rung n) := jet i j (refPair z u n)

theorem onBond_swap (z u : ℝ) (i j : Rung n) : onBond z u i j = onBond z u j i :=
  jet_swap i j _

theorem onBond_joint (hn : 0 < n) (hz : 0 < z) (u : ℝ) (hj : j ∈ links i) :
    joint i j (onBond z u i j) = -deposit z u i j := by
  rw [onBond,joint_jet,refPair,map_neg,map_neg,link_deposit hn hz u hj]

theorem onBond_single (hn : 0 < n) (hz : 0 < z) (u : ℝ) (hj : j ∈ links i) :
    single i j (onBond z u i j) = -∑ k ∈ (links i).erase j, deposit z u i k := by
  rw [onBond,single_jet,refPair,map_neg,map_neg,away_eq,link_deposit hn hz u hj,source_links hn hz,
    ← add_sum_erase _ _ hj,add_sub_cancel_left]

theorem onBond_weight (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hj : j ∈ links i) :
    total (single i j (onBond z u i j)) ≤ 3 * stake z u := by
  rw [onBond_single hn hz u hj,total_neg]
  refine (total_sum _ _).trans_eq ?_
  rw [sum_congr rfl (fun k hk => deposit_total hz hu (link_ne (mem_erase.mp hk).2)),sum_const,
    card_erase_of_mem hj,link_count hn,nsmul_eq_mul]
  norm_num

theorem onBond_iso (z u : ℝ) (i j : Rung n) :
    Isotropic (single i j (onBond z u i j)) := by
  rw [onBond,single_jet]; exact (ref_control z u n).1.single' _ _

def defect (z u : ℝ) (i j : Rung n) :=
  remainder z u i j (onBond z u i j) - ((1+credit u:ℝ):ℂ) • deposit z u i j

theorem defect_eq (hn : 0 < n) (hz : 0 < z) (u : ℝ) (hj : j ∈ links i) :
    let x := onBond z u i j
    let X := single i j x
    let Y := single j i x
    defect z u i j =
      localInverse i j x * pairOp z i j X + localInverse i j x * pairOp z i j Y +
      hit i (pairOp z i j (X*Y)) + localInverse i j x * balance z u i j x -
      (credit u:ℂ) • (X*Y) - (credit u:ℂ) • (1:BellVec n) := by
  dsimp only
  have hx : onBond z u i j 0 = 1 := jet_vac _ _ _
  rw [defect,remainder_eq hz (link_ne hj) hx,double,onBond_joint hn hz u hj,
    map_add,map_neg,map_add,map_neg,deposit_diagonal hz u (link_ne hj),smul_add,smul_neg]
  push_cast
  module

theorem residual_eq (n : ℕ) (hz : 0 < z) {g : ℝ}
    (hu : (g - 1/2 + (7/2)*credit u)*u = 1) :
    residual g z (refPair z u n) =
      stripVac (∑ i : Rung n, ∑ a : Bool, defect z u i (i+lattice n a)) := by
  have ha (i j : Rung n) : activity j (onBond z u i j) = hit j (refPair z u n) := by
    rw [onBond_swap,onBond,activity_jet]
  have hb (i j : Rung n) : activity i (onBond z u i j) = hit i (refPair z u n) := activity_jet _ _ _
  simp only [defect,remainder,hb,ha,sum_sub_distrib,← Finset.smul_sum]
  rw [edge_accum (fun i => hit i (refPair z u n)),← number_eq,residual]
  change stripVac (_ + vacuumColumn z (refPair z u n)) =
    stripVac (vacuumColumn z (refPair z u n) - _ - _ - _)
  unfold refPair
  rw [map_neg,source_number hz]
  simp only [deposit,← Finset.smul_sum]
  congr 1
  have he : (g:ℂ) * u = 1 + (1+credit u:ℂ) * (u / 2) - credit u * 4 * (u:ℂ) := by
    have hh := congrArg Complex.ofReal hu
    push_cast at hh
    linear_combination hh
  rw [smul_neg,smul_smul,he]
  push_cast
  module

end Bilayer.Triplet.Cluster
