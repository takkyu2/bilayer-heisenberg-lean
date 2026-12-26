module

public import Bilayer.Weighted.Small5NearRule
public import Bilayer.Weighted.Small5NearPrice
public import Bilayer.Weighted.Wide5NearRule
public import Bilayer.Weighted.Wide5NearPrice
public import Bilayer.Weighted.Small5SharpRule
public import Bilayer.Weighted.Small5SharpPrice
public import Bilayer.Weighted.Wide5SharpRule
public import Bilayer.Weighted.Wide5SharpPrice

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Weighted
open Function Translation Compact


/-! # The fifth-order estimates for all positive even side lengths -/

set_option maxRecDepth 30000

namespace Small5.Near


theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 263/48 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-87/16) := by
  have hd : Domain units z₀ (1/(48*(263/48))) := by
    refine ⟨pos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine sloped_gap (f:=ceiling) (m:=5) (k:=4) (G:=263/48)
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

end Small5.Near

namespace Wide5.Near


theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 263/48 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-87/16) := by
  have hd : Domain units z₀ (1/(48*(263/48))) := by
    refine ⟨pos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine sloped_gap (f:=ceiling) (m:=5) (k:=4) (G:=263/48)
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

end Wide5.Near

namespace Small5.Sharp


theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 23/4 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-939/200) := by
  have hd : Domain units z₀ (1/(48*(23/4))) := by
    refine ⟨pos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine sloped_gap (f:=ceiling) (m:=5) (k:=4) (G:=23/4)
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

end Small5.Sharp

namespace Wide5.Sharp


theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 23/4 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-939/200) := by
  have hd : Domain units z₀ (1/(48*(23/4))) := by
    refine ⟨pos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine sloped_gap (f:=ceiling) (m:=5) (k:=4) (G:=23/4)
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

end Wide5.Sharp

theorem for_positive {n : ℕ} {g : ℝ} (hn : 0 < n) (hg : 263/48 ≤ g)
    {X : Wave (box n g)} (hX : Ground (box n g) X) :
    RayleighGap (box n g) X (g-87/16) := by
  by_cases h : n = 1
  · subst n
    exact Small5.Near.lower ⟨by decide, fun _ => rfl⟩ hn hg hX
  have hc : Wide5.chart.Fits n := by
    simp [Wide5.chart,Chart.Fits,side]
    omega
  exact Wide5.Near.lower hc hn hg hX

theorem for_positive_sharp {n : ℕ} {g : ℝ} (hn : 0 < n) (hg : 23/4 ≤ g)
    {X : Wave (box n g)} (hX : Ground (box n g) X) :
    RayleighGap (box n g) X (g-939/200) := by
  by_cases h : n = 1
  · subst n
    exact Small5.Sharp.lower ⟨by decide, fun _ => rfl⟩ hn hg hX
  have hc : Wide5.chart.Fits n := by
    simp [Wide5.chart,Chart.Fits,side]
    omega
  exact Wide5.Sharp.lower hc hn hg hX

end Bilayer.Triplet.Cluster.Diagram.Weighted

namespace Bilayer.Triplet
open Translation

theorem gap_five {g : ℝ} (hg : 263/48 ≤ g) : UniformGap g (g-87/16) := by
  intro n x hx
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    intro v hv
    have hm := scaled_bound (n:=0) (by unfold cost; norm_num; linarith) hx v hv
    exact (mul_le_mul_of_nonneg_right (by unfold cost; norm_num; linarith) (mass_nonneg v)).trans hm
  exact Cluster.Diagram.Weighted.for_positive h hg hx

theorem gap_five_sharp {g : ℝ} (hg : 23/4 ≤ g) : UniformGap g (g-939/200) := by
  intro n x hx
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    intro v hv
    have hm := scaled_bound (n:=0) (by unfold cost; norm_num; linarith) hx v hv
    exact (mul_le_mul_of_nonneg_right (by unfold cost; norm_num; linarith) (mass_nonneg v)).trans hm
  exact Cluster.Diagram.Weighted.for_positive_sharp h hg hx

end Bilayer.Triplet
