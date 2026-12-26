module

public import Bilayer.Diagram.Verified
public import Bilayer.Diagram.Bulk3
public import Bilayer.Diagram.Torus3

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # A third-order lower bound in the full Hilbert space -/

set_option maxRecDepth 120000
set_option maxHeartbeats 10000000

theorem Bulk3.sizes : Three.audited Bulk3.chart Bulk3.rest := by decide +kernel
theorem Torus3.sizes : Three.audited Torus3.chart Torus3.rest := by decide +kernel

theorem Bulk3.primary_bound : rate Bulk3.restPairs (1/281) ≤ Three.U := by
  norm_num [rate,Bulk3.restPairs,Three.U]
theorem Torus3.primary_bound : rate Torus3.restPairs (1/281) ≤ Three.U := by
  norm_num [rate,Torus3.restPairs,Three.U]

theorem bound_three {n : ℕ} {g : ℝ} (hn : 0 < n) (hg : 281/48 ≤ g)
    {X : Wave (box n g)} (hX : Ground (box n g) X) :
    RayleighGap (box n g) X (g-584/100) := by
  by_cases h : n = 1
  · subst n
    exact Three.certified (c:=Torus3.chart) ⟨by decide, fun _ => rfl⟩ hn Torus3.valid Torus3.error_bound
      Torus3.sizes Torus3.primary_bound hg hX
  have hc : Bulk3.chart.Fits n := by
    simp [Bulk3.chart,Chart.Fits,side]
    omega
  exact Three.certified hc hn Bulk3.valid Bulk3.error_bound
    Bulk3.sizes Bulk3.primary_bound hg hX

end Bilayer.Triplet.Cluster.Diagram

namespace Bilayer.Triplet
open Translation

theorem gap_three {g : ℝ} (hg : 281/48 ≤ g) : UniformGap g (g-584/100) := by
  intro n x hx
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    intro v hv
    have hm := scaled_bound (n:=0) (by unfold cost; norm_num; linarith) hx v hv
    exact (mul_le_mul_of_nonneg_right (by unfold cost; norm_num; linarith) (mass_nonneg v)).trans hm
  exact Cluster.Diagram.bound_three h hg hx

end Bilayer.Triplet
