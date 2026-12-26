module

public import Bilayer.Interior.Side.Combine

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Interior.Side
open Marker Function


open Translation
variable {n : ℕ} {i j : Rung n} {M : Finset (Rung n)}
variable {C Y T : BellVec n} {z u v A B r b t : ℝ}

open Spin Corner Paths
variable {f : ℕ → ℝ}

def net (z u v A B : ℝ) (f : ℕ → ℝ) (d : ℕ) :=
  gross z u v A B d - (4-d:ℝ)*f d

theorem net_star (hn : 0 < n) (hz : 0 < z) (hz' : 2*z^2+B ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (ha : 18*stake z v ≤ A) (hb : 0 ≤ B)
    (hy : Lies M Y) (hi : i ∈ M) :
    (∑ j ∈ links i, charge z u v A B f M Y i j) + total (∑ j ∈ links i, Paths.carry z u v M Y i j) ≤
      net z u v A B f (degree M i) * total Y + incoming u M Y i - outgoing u M Y i := by
  have hd : ((links i \ M).card : ℝ) = 4 - degree M i := by
    rw [card_sdiff,link_count hn,inter_comm,← degree,Nat.cast_sub (degree_le hn M i)]
    norm_num
  simp only [charge,hi,true_and,sum_sub_distrib]
  rw [← sum_filter,← sdiff_eq_filter,sum_const,nsmul_eq_mul,hd,net]
  linarith only [combine hn hz hz' hu hu' hv hv' ha hb hy hi]

end Bilayer.Triplet.Cluster.Interior.Side
