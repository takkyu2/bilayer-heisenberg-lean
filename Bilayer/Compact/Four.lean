module

public import Bilayer.Compact.Criterion
public import Bilayer.Compact.Region
public import Bilayer.Compact.Side4
public import Bilayer.Compact.Large4

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Compact
open Function Translation

/-! # A full-space estimate by the fourth-order polynomial -/

set_option maxRecDepth 30000

namespace Side4

def ceiling (j : ℕ) : ℕ := if j = 4 then 714769718391 else 0

theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 271/48 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-45/8) := by
  have hu : rate restPairs (1/271) ≤ Four.U := by norm_num [rate,restPairs,Four.U]
  have hl (j : ℕ) (hj : j ≤ 4) : LowBound chart 271 sourceData imageData j (ceiling j) := by
    interval_cases j
    · exact step0
    · exact step1
    · exact step2
    · exact step3
    · exact step4
  refine combined_criterion (c:=chart) (D:=271) (v:=restPairs) (V:=rest) (m:=4)
    (by unfold limited chart; decide) hc hn Four.pos Four.val (by norm_num)
    (by norm_num [Four.a]) (by norm_num [Four.b]) (by norm_num [Four.R])
    Four.tested prepared (by norm_num; exact hu) sizes ?_ ?_ hl remainder ?_
    (by norm_num; exact hg) hψ
  · norm_num [cash,unit,Four.a]
  · norm_num [cash,unit,Four.b]
  norm_num [cash,unit,expense,cumulative,ceiling,Four.R,Four.V]

end Side4


namespace Large4

def ceiling (j : ℕ) : ℕ := if j = 4 then 875833724854 else 0

theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 271/48 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-45/8) := by
  have hu : rate restPairs (1/271) ≤ Four.U := by norm_num [rate,restPairs,Four.U]
  have hl (j : ℕ) (hj : j ≤ 4) : LowBound chart 271 sourceData imageData j (ceiling j) := by
    interval_cases j
    · exact step0
    · exact step1
    · exact step2
    · exact step3
    · exact step4
  refine combined_criterion (c:=chart) (D:=271) (v:=restPairs) (V:=rest) (m:=4)
    (by unfold limited chart; decide) hc hn Four.pos Four.val (by norm_num)
    (by norm_num [Four.a]) (by norm_num [Four.b]) (by norm_num [Four.R])
    Four.tested prepared (by norm_num; exact hu) sizes ?_ ?_ hl remainder ?_
    (by norm_num; exact hg) hψ
  · norm_num [cash,unit,Four.a]
  · norm_num [cash,unit,Four.b]
  norm_num [cash,unit,expense,cumulative,ceiling,Four.R,Four.V]

end Large4

theorem for_positive {n : ℕ} {g : ℝ} (hn : 0 < n) (hg : 271/48 ≤ g)
    {X : Wave (box n g)} (hX : Ground (box n g) X) :
    RayleighGap (box n g) X (g-45/8) := by
  by_cases h : n = 1
  · subst n
    exact Side4.lower ⟨by decide, fun _ => rfl⟩ hn hg hX
  have hc : Large4.chart.Fits n := by
    simp [Large4.chart,Chart.Fits,side]
    omega
  exact Large4.lower hc hn hg hX

end Bilayer.Triplet.Cluster.Diagram.Compact

namespace Bilayer.Triplet
open Translation

theorem gap_four {g : ℝ} (hg : 271/48 ≤ g) : UniformGap g (g-45/8) := by
  intro n x hx
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    intro v hv
    have hm := scaled_bound (n:=0) (by unfold cost; norm_num; linarith) hx v hv
    exact (mul_le_mul_of_nonneg_right (by unfold cost; norm_num; linarith) (mass_nonneg v)).trans hm
  exact Cluster.Diagram.Compact.for_positive h hg hx

end Bilayer.Triplet
