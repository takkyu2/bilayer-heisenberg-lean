module

public import Bilayer.Stamp.FaceFinal
public import Bilayer.Stamp.WindFinal
public import Bilayer.Contact.Bind

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


open Diagram.Slices

theorem for_positive_stamp {n : ℕ} {g : ℝ} (hn : 0 < n) (hg : 493/96 ≤ g)
    {X : Wave (box n g)} (hX : Ground (box n g) X) :
    RayleighGap (box n g) X (g-101/20) := by
  by_cases h : n = 1
  · subst n
    intro v hv
    have hb := Face.four (by linarith) hX v hv
    exact (mul_le_mul_of_nonneg_right (by linarith) (mass_nonneg v)).trans hb
  have hc : Wide6.chart.Fits n := by
    simp [Wide6.chart,Wide5.chart,Chart.Fits,side]
    omega
  exact Wind.lower hc hn hg (charted_wide n) Wind.good_pos Wind.good_neg hX

theorem for_positive_stamp_sharp {n : ℕ} {g : ℝ} (hn : 0 < n) (hg : 493/96 ≤ g)
    {X : Wave (box n g)} (hX : Ground (box n g) X) :
    RayleighGap (box n g) X (g-939/200) := by
  by_cases h : n = 1
  · subst n
    exact Face.four (by linarith) hX
  have hc : Wide6.chart.Fits n := by
    simp [Wide6.chart,Wide5.chart,Chart.Fits,side]
    omega
  exact Wind.contact_lower hc hn hg (charted_wide n) Wind.good_pos Wind.good_neg hX

end Bilayer.Triplet.Cluster.Stamp

namespace Bilayer.Triplet
open Translation

theorem gap_stamp {g : ℝ} (hg : 493/96 ≤ g) : UniformGap g (g-101/20) := by
  intro n x hx
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    intro v hv
    have hm := scaled_bound (n:=0) (by unfold cost; norm_num; linarith) hx v hv
    exact (mul_le_mul_of_nonneg_right (by unfold cost; norm_num; linarith) (mass_nonneg v)).trans hm
  exact Cluster.Stamp.for_positive_stamp h hg hx

theorem gap_stamp_sharp {g : ℝ} (hg : 493/96 ≤ g) : UniformGap g (g-939/200) := by
  intro n x hx
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    intro v hv
    have hm := scaled_bound (n:=0) (by unfold cost; norm_num; linarith) hx v hv
    exact (mul_le_mul_of_nonneg_right (by unfold cost; norm_num; linarith) (mass_nonneg v)).trans hm
  exact Cluster.Stamp.for_positive_stamp_sharp h hg hx

end Bilayer.Triplet
