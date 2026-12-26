module

public import Bilayer.Paired.Four.Final
public import Bilayer.Paired.Column.Sew
public import Bilayer.Paired.Join

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


open Diagram.Slices

theorem for_positive_paired {n : ℕ} {g : ℝ} (hn : 0 < n) (hg : 241/48 ≤ g)
    {X : Wave (box n g)} (hX : Ground (box n g) X) :
    RayleighGap (box n g) X (g-939/200) := by
  by_cases h : n = 1
  · subst n
    exact TinyBox.four (by linarith) hX
  have hc : Wide6.chart.Fits n := by
    simp [Wide6.chart,Wide5.chart,Chart.Fits,side]
    omega
  exact Paired.lower hc hn (by linarith) (charted_wide n) Paired.good_pos Paired.good_neg hX

end Bilayer.Triplet.Cluster.Stamp

namespace Bilayer.Triplet
open Translation

theorem gap_paired {g : ℝ} (hg : 241/48 ≤ g) : UniformGap g (g-939/200) := by
  intro n x hx
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    intro v hv
    have hm := scaled_bound (n:=0) (by unfold cost; norm_num; linarith) hx v hv
    exact (mul_le_mul_of_nonneg_right (by unfold cost; norm_num; linarith) (mass_nonneg v)).trans hm
  exact Cluster.Stamp.for_positive_paired h hg hx

end Bilayer.Triplet
