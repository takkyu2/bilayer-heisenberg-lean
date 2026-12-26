module

public import Bilayer.Cluster.Rates

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

open Translation

variable {n : ℕ} {z u A B : ℝ} {i j : Rung n} {M : Finset (Rung n)}

/-! # Summing a column at fixed occupied support -/

variable {C Y : BellVec n}

theorem tracePrice_nonnegative (hz : 0 < z) (hu : 0 ≤ u) (ha : 0 ≤ A) (hb : 0 ≤ B)
    {d : ℕ} (hd : d ≤ 4) : 0 ≤ tracePrice z u A B d := by
  have h : 0 ≤ (4:ℝ)-d := sub_nonneg.mpr (by exact_mod_cast hd)
  have he := stake_nonneg hz hu
  unfold tracePrice loadPair room fullMax
  positivity

theorem total_traces (hy : Lies M Y) (i : Rung n) :
    ∑ j ∈ links i ∩ M, total (tracePair i j Y) ≤
      Real.sqrt (degree M i * ((degree M i:ℝ)+2)) * total Y := by
  have he : i ∉ links i ∩ M := fun h => link_ne (mem_inter.mp h).1 rfl
  simp only [(lies_trace hy _ _).total,hy.total,degree]
  exact sum_traces he _

theorem total_scatters (hy : Lies M Y) (hi : i ∈ M) :
    ∑ j ∈ links i ∩ M, total (scatt i j Y) ≤
      Real.sqrt (degree M i * (2*(degree M i:ℝ)+2)) * total Y := by
  have he : i ∉ links i ∩ M := fun h => link_ne (mem_inter.mp h).1 rfl
  rw [hy.total]
  exact (sum_congr rfl fun j hj =>
    (lies_scatt hy (hy.filled hi) (hy.filled (mem_inter.mp hj).2)).total).le.trans (sum_scattering he _)

theorem root_fee (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hy : Lies M Y) (hi : i ∈ M) :
    ∑ j ∈ links i, fee z u A B M Y i j ≤ price z u A B (degree M i) * total Y := by
  have he : (links i \ M).card = 4 - degree M i := by
    rw [card_sdiff,link_count hn,inter_comm,degree]
  have hd : ((links i \ M).card : ℝ) = 4 - degree M i := by
    rw [he,Nat.cast_sub (degree_le hn M i)]
    norm_num
  have htr := mul_le_mul_of_nonneg_left (total_traces hy i)
    (tracePrice_nonnegative hz hu ha hb (degree_le hn M i))
  have hsc := total_scatters hy hi
  simp only [fee,ite_eq_left hi]
  rw [sum_ite,show {x ∈ links i | x ∈ M} = links i ∩ M by ext; simp,← sdiff_eq_filter]
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  rw [show #(links i ∩ M) = degree M i from rfl,hd,price]
  linarith only [htr,hsc]

def column (z u : ℝ) (C : BellVec n) : Op (Rung n) :=
  ∑ i, ∑ a : Bool, bill z u i (i+lattice n a) (jet i (i+lattice n a) C)

theorem Control.fixed (hc : Control z u A B C) (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hy : Lies M Y) :
    total (column z u C Y) ≤ ∑ i ∈ M, price z u A B (degree M i) * total Y := by
  simp only [column,LinearMap.sum_apply]
  refine (total_sum _ _).trans ?_
  refine le_trans (b := ∑ i, ∑ a : Bool, (fee z u A B M Y i (i+lattice n a) +
    fee z u A B M Y (i+lattice n a) i)) ?_ ?_
  · exact sum_le_sum fun i _ => (total_sum _ _).trans
      (sum_le_sum fun a _ => hc.edge hn hz hu (link_add i a) hy)
  rw [roots hn (fee z u A B M Y),← sum_subset (subset_univ M) (fun i _ hi => by simp [fee,hi])]
  exact sum_le_sum fun _ hi => root_fee hn hz hu ha hb hy hi

end Bilayer.Triplet.Cluster
