module

public import Bilayer.Spin.Small5EntryRule
public import Bilayer.Weighted.Small5EntryPrice
public import Bilayer.Spin.Wide5EntryRule
public import Bilayer.Weighted.Wide5EntryPrice
public import Bilayer.Spin.Small5TargetRule
public import Bilayer.Weighted.Small5TargetPrice
public import Bilayer.Spin.Wide5TargetRule
public import Bilayer.Weighted.Wide5TargetPrice

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Spin
open Function Translation Diagram Diagram.Compact Diagram.Weighted


/-! # The fifth-order estimates for all positive even side lengths -/

set_option maxRecDepth 30000

namespace Small5Entry
open Diagram.Weighted.Small5 Diagram.Weighted.Small5.Entry


theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 27/5 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-107/20) := by
  have hd : Domain units z₀ (1/(48*(27/5))) := by
    refine ⟨pos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine sloped_gap (f:=ceiling) (m:=5) (k:=4) (G:=27/5)
    (c:=chart) (s:=units) (v':=nearPairs) (L:=added) (F:=localData)
    (by unfold limited chart; decide) hc hn (by norm_num) hd
    (by norm_num [a]) (by norm_num [b]) (by norm_num [R]) tested
    start_ok added_ok degree_ok ?_ sizes ?_ ?_ recovered steps rest
    (start_barrier (U:=U) (k:=17280) (by decide) (by norm_num)
      (by constructor <;> norm_num [M])) ?_ hg hψ
  · norm_num [units,Units.limit,rate,nearPairs,U]
  · norm_num [cash,unit,a]
  · norm_num [cash,unit,b]
  norm_num [cash,unit,expense,cumulative,ceiling,R,V,M,U,rate,startRate]

end Small5Entry

namespace Wide5Entry
open Diagram.Weighted.Wide5 Diagram.Weighted.Wide5.Entry


theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 27/5 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-107/20) := by
  have hd : Domain units z₀ (1/(48*(27/5))) := by
    refine ⟨pos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine sloped_gap (f:=ceiling) (m:=5) (k:=4) (G:=27/5)
    (c:=chart) (s:=units) (v':=nearPairs) (L:=added) (F:=localData)
    (by unfold limited chart; decide) hc hn (by norm_num) hd
    (by norm_num [a]) (by norm_num [b]) (by norm_num [R]) tested
    start_ok added_ok degree_ok ?_ sizes ?_ ?_ recovered steps rest
    (start_barrier (U:=U) (k:=8640) (by decide) (by norm_num)
      (by constructor <;> norm_num [M])) ?_ hg hψ
  · norm_num [units,Units.limit,rate,nearPairs,U]
  · norm_num [cash,unit,a]
  · norm_num [cash,unit,b]
  norm_num [cash,unit,expense,cumulative,ceiling,R,V,M,U,rate,startRate]

end Wide5Entry

namespace Small5Target
open Diagram.Weighted.Small5 Diagram.Weighted.Small5.Target


theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 45/8 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-939/200) := by
  have hd : Domain units z₀ (1/(48*(45/8))) := by
    refine ⟨pos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine sloped_gap (f:=ceiling) (m:=5) (k:=4) (G:=45/8)
    (c:=chart) (s:=units) (v':=nearPairs) (L:=added) (F:=localData)
    (by unfold limited chart; decide) hc hn (by norm_num) hd
    (by norm_num [a]) (by norm_num [b]) (by norm_num [R]) tested
    start_ok added_ok degree_ok ?_ sizes ?_ ?_ recovered steps rest
    (start_barrier (U:=U) (k:=17280) (by decide) (by norm_num)
      (by constructor <;> norm_num [M])) ?_ hg hψ
  · norm_num [units,Units.limit,rate,nearPairs,U]
  · norm_num [cash,unit,a]
  · norm_num [cash,unit,b]
  norm_num [cash,unit,expense,cumulative,ceiling,R,V,M,U,rate,startRate]

end Small5Target

namespace Wide5Target
open Diagram.Weighted.Wide5 Diagram.Weighted.Wide5.Target


theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 45/8 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-939/200) := by
  have hd : Domain units z₀ (1/(48*(45/8))) := by
    refine ⟨pos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine sloped_gap (f:=ceiling) (m:=5) (k:=4) (G:=45/8)
    (c:=chart) (s:=units) (v':=nearPairs) (L:=added) (F:=localData)
    (by unfold limited chart; decide) hc hn (by norm_num) hd
    (by norm_num [a]) (by norm_num [b]) (by norm_num [R]) tested
    start_ok added_ok degree_ok ?_ sizes ?_ ?_ recovered steps rest
    (start_barrier (U:=U) (k:=8640) (by decide) (by norm_num)
      (by constructor <;> norm_num [M])) ?_ hg hψ
  · norm_num [units,Units.limit,rate,nearPairs,U]
  · norm_num [cash,unit,a]
  · norm_num [cash,unit,b]
  norm_num [cash,unit,expense,cumulative,ceiling,R,V,M,U,rate,startRate]

end Wide5Target

theorem for_positive {n : ℕ} {g : ℝ} (hn : 0 < n) (hg : 27/5 ≤ g)
    {X : Wave (box n g)} (hX : Ground (box n g) X) :
    RayleighGap (box n g) X (g-107/20) := by
  by_cases h : n = 1
  · subst n
    exact Small5Entry.lower ⟨by decide, fun _ => rfl⟩ hn hg hX
  have hc : Wide5.chart.Fits n := by
    simp [Wide5.chart,Chart.Fits,side]
    omega
  exact Wide5Entry.lower hc hn hg hX

theorem for_positive_sharp {n : ℕ} {g : ℝ} (hn : 0 < n) (hg : 45/8 ≤ g)
    {X : Wave (box n g)} (hX : Ground (box n g) X) :
    RayleighGap (box n g) X (g-939/200) := by
  by_cases h : n = 1
  · subst n
    exact Small5Target.lower ⟨by decide, fun _ => rfl⟩ hn hg hX
  have hc : Wide5.chart.Fits n := by
    simp [Wide5.chart,Chart.Fits,side]
    omega
  exact Wide5Target.lower hc hn hg hX

end Bilayer.Triplet.Cluster.Spin

namespace Bilayer.Triplet
open Translation

theorem gap_spin {g : ℝ} (hg : 27/5 ≤ g) : UniformGap g (g-107/20) := by
  intro n x hx
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    intro v hv
    have hm := scaled_bound (n:=0) (by unfold cost; norm_num; linarith) hx v hv
    exact (mul_le_mul_of_nonneg_right (by unfold cost; norm_num; linarith) (mass_nonneg v)).trans hm
  exact Cluster.Spin.for_positive h hg hx

theorem gap_spin_sharp {g : ℝ} (hg : 45/8 ≤ g) : UniformGap g (g-939/200) := by
  intro n x hx
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    intro v hv
    have hm := scaled_bound (n:=0) (by unfold cost; norm_num; linarith) hx v hv
    exact (mul_le_mul_of_nonneg_right (by unfold cost; norm_num; linarith) (mass_nonneg v)).trans hm
  exact Cluster.Spin.for_positive_sharp h hg hx

end Bilayer.Triplet
