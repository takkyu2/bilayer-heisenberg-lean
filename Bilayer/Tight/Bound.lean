module

public import Bilayer.Tight.Checked
public import Bilayer.Tight.Large
public import Bilayer.Tight.Side

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # An improved third-order lower bound in the full Hilbert space -/

set_option maxRecDepth 120000
set_option maxHeartbeats 10000000

theorem Bulk3.sizes277 : Tilt.audited Bulk3.chart Bulk3.rest := by decide +kernel
theorem Torus3.sizes277 : Tilt.audited Torus3.chart Torus3.rest := by decide +kernel

theorem Bulk3.primary277 : rate Bulk3.restPairs (1/277) ≤ Tilt.U := by
  norm_num [rate,Bulk3.restPairs,Tilt.U]
theorem Torus3.primary277 : rate Torus3.restPairs (1/277) ≤ Tilt.U := by
  norm_num [rate,Torus3.restPairs,Tilt.U]

theorem bound_tilt {n : ℕ} {g : ℝ} (hn : 0 < n) (hg : 277/48 ≤ g)
    {X : Wave (box n g)} (hX : Ground (box n g) X) :
    RayleighGap (box n g) X (g-23/4) := by
  by_cases h : n = 1
  · subst n
    exact Tilt.certified (c:=Torus3.chart) ⟨by decide, fun _ => rfl⟩ hn Torus3.valid277 Torus3.cost277
      Torus3.sizes277 Torus3.primary277 hg hX
  have hc : Bulk3.chart.Fits n := by
    simp [Bulk3.chart,Chart.Fits,side]
    omega
  exact Tilt.certified hc hn Bulk3.valid277 Bulk3.cost277
    Bulk3.sizes277 Bulk3.primary277 hg hX

end Bilayer.Triplet.Cluster.Diagram

namespace Bilayer.Triplet
open Translation

theorem gap_tilt {g : ℝ} (hg : 277/48 ≤ g) : UniformGap g (g-23/4) := by
  intro n x hx
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    intro v hv
    have hm := scaled_bound (n:=0) (by unfold cost; norm_num; linarith) hx v hv
    exact (mul_le_mul_of_nonneg_right (by unfold cost; norm_num; linarith) (mass_nonneg v)).trans hm
  exact Cluster.Diagram.bound_tilt h hg hx

end Bilayer.Triplet
