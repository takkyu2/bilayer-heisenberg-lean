module

public import Bilayer.Marker.Offer

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function


open Translation
variable {n : ℕ} {i j : Rung n} {M : Finset (Rung n)}
variable {C Y T : BellVec n} {z u v A B r b t : ℝ}

variable {f : ℕ → ℝ} {L : ℝ}

def Prepaid (z u v A B L : ℝ) (f : ℕ → ℝ) (C : BellVec n) : Prop :=
  Adjacent.Compatible z u v A B C ∧ CentreBound z u v A B L f C

theorem Prepaid.terminal (hc : Prepaid z u v A B r f C) (hy : Profile Y r b)
    (hn : 0 < n) (hz : 0 < z) (hz' : z^2 ≤ 1/2) (hu : 0 ≤ u) (hu' : u ≤ 1/4)
    (hB : 0 ≤ B) : Grant z u v (A+(r-b)) (B+b) f (C+Y) :=
  award hc.1 hc.2 hy le_rfl hn hz hz' hu hu' hB

theorem Prepaid.half (hc : Prepaid z u v A B r f C) (hy : Profile Y r b)
    (hn : 0 < n) (hz : 0 < z) (hz' : z^2 ≤ 1/2) (hu : 0 ≤ u) (hu' : u ≤ 1/4)
    (hB : 0 ≤ B) :
    Grant z u v (A+(1/2)*(r-b)) (B+(1/2)*b) f (C+(1/2:ℂ) • Y) := by
  have h := award hc.1 hc.2 (rescale hy (show (0:ℝ) ≤ 1/2 by norm_num))
    (by linarith [hy.range.1,hy.range.2]) hn hz hz' hu hu' hB
  rwa [← mul_sub,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at h

theorem Prepaid.zero (hc : Prepaid z u v A B r f C) (hy : Profile Y r b)
    (hn : 0 < n) (hz : 0 < z) (hz' : z^2 ≤ 1/2) (hu : 0 ≤ u) (hu' : u ≤ 1/4)
    (hB : 0 ≤ B) : Grant z u v A B f C := by
  have h := award hc.1 hc.2 (rescale hy (show (0:ℝ) ≤ 0 from le_rfl))
    (by linarith [hy.range.1,hy.range.2]) hn hz hz' hu hu' hB
  simpa only [zero_mul,sub_zero,add_zero,Complex.ofReal_zero,zero_smul] using h

end Bilayer.Triplet.Cluster.Marker
