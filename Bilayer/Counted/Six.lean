module

public import Bilayer.Counted.Criterion
public import Bilayer.Counted.Small6FirstRule
public import Bilayer.Slices.Small6EarlyPrice
public import Bilayer.Counted.Wide6FirstRule
public import Bilayer.Slices.Wide6EarlyPrice
public import Bilayer.Counted.Small6HighRule
public import Bilayer.Counted.Small6HighPrice
public import Bilayer.Counted.Wide6HighRule
public import Bilayer.Counted.Wide6HighPrice

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Diagram.Slices


/-! # Projected sixth-order estimates for all positive even side lengths -/

set_option maxRecDepth 30000
set_option maxHeartbeats 1400000

namespace Small6First
open Diagram.Slices.Small6 Diagram.Slices.Small6.Early


theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 253/48 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-41/8) := by
  have hd : Domain units z₀ (1/(48*(253/48))) := by
    refine ⟨pos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine gap_counted (f:=ceiling) (m:=6) (k:=5) (mask:=mask) (G:=253/48)
    (c:=chart) (s:=units) (v':=nearPairs) (L:=added) (F:=localData)
    (by unfold limited chart; decide) hc hn (by norm_num) hd
    (by norm_num [b]) (by norm_num [R]) tested
    start_ok added_ok (by norm_num [units,p,Units.limit]) ?_ degree_ok ?_ sizes ?_ ?_ recovered steps rest
    (start_barrier (U:=U) (k:=17280) (by decide) (by norm_num)
      (by constructor <;> norm_num [M])) ?_ hg hψ
  · refine ⟨row0,added.tail,rfl,⟨rfl,rfl,?_⟩,?_⟩
    · intro z
      rw [show table row0.x = folded by decide +kernel]
      exact folded_eq hn hc z
    rw [show sumPlan units (xs [row0]) = 36714836982 by decide +kernel,stake,val]
    norm_num [cash,unit,p,Q]
  · norm_num [units,Units.limit,rate,nearPairs,Weighted.Small5.nearPairs,U]
  · norm_num [cash,unit,a]
  · norm_num [cash,unit,b]
  norm_num [cash,unit,expense,cumulative,ceiling,R,V,M,U,rate,startRate,nearPairs,Weighted.Small5.nearPairs]

end Small6First

namespace Wide6First
open Diagram.Slices.Wide6 Diagram.Slices.Wide6.Early


theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 253/48 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-41/8) := by
  have hd : Domain units z₀ (1/(48*(253/48))) := by
    refine ⟨pos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine gap_counted (f:=ceiling) (m:=6) (k:=5) (mask:=mask) (G:=253/48)
    (c:=chart) (s:=units) (v':=nearPairs) (L:=added) (F:=localData)
    (by unfold limited chart; decide) hc hn (by norm_num) hd
    (by norm_num [b]) (by norm_num [R]) tested
    start_ok added_ok (by norm_num [units,p,Units.limit]) ?_ degree_ok ?_ sizes ?_ ?_ recovered steps rest
    (start_barrier (U:=U) (k:=8640) (by decide) (by norm_num)
      (by constructor <;> norm_num [M])) ?_ hg hψ
  · refine ⟨row0,added.tail,rfl,⟨rfl,rfl,?_⟩,?_⟩
    · intro z
      rw [show table row0.x = unfolded by decide +kernel]
      exact wide_eq hn z
    rw [show sumPlan units (xs [row0]) = 36714836984 by decide +kernel,stake,val]
    norm_num [cash,unit,p,Q]
  · norm_num [units,Units.limit,rate,nearPairs,Weighted.Wide5.nearPairs,U]
  · norm_num [cash,unit,a]
  · norm_num [cash,unit,b]
  norm_num [cash,unit,expense,cumulative,ceiling,R,V,M,U,rate,startRate,nearPairs,Weighted.Wide5.nearPairs]

end Wide6First

namespace Small6High
open Diagram.Slices.Small6 Diagram.Slices.Small6.High


theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 127/24 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-939/200) := by
  have hd : Domain units z₀ (1/(48*(127/24))) := by
    refine ⟨pos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine gap_counted (f:=ceiling) (m:=6) (k:=5) (mask:=mask) (G:=127/24)
    (c:=chart) (s:=units) (v':=nearPairs) (L:=added) (F:=localData)
    (by unfold limited chart; decide) hc hn (by norm_num) hd
    (by norm_num [b]) (by norm_num [R]) tested
    start_ok added_ok (by norm_num [units,p,Units.limit]) ?_ degree_ok ?_ sizes ?_ ?_ recovered steps rest
    (start_barrier (U:=U) (k:=17280) (by decide) (by norm_num)
      (by constructor <;> norm_num [M])) ?_ hg hψ
  · refine ⟨row0,added.tail,rfl,⟨rfl,rfl,?_⟩,?_⟩
    · intro z
      rw [show table row0.x = folded by decide +kernel]
      exact folded_eq hn hc z
    rw [show sumPlan units (xs [row0]) = 36961993926 by decide +kernel,stake,val]
    norm_num [cash,unit,p,Q]
  · norm_num [units,Units.limit,rate,nearPairs,Weighted.Small5.nearPairs,U]
  · norm_num [cash,unit,a]
  · norm_num [cash,unit,b]
  norm_num [cash,unit,expense,cumulative,ceiling,R,V,M,U,rate,startRate,nearPairs,Weighted.Small5.nearPairs]

end Small6High

namespace Wide6High
open Diagram.Slices.Wide6 Diagram.Slices.Wide6.High


theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 127/24 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-939/200) := by
  have hd : Domain units z₀ (1/(48*(127/24))) := by
    refine ⟨pos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine gap_counted (f:=ceiling) (m:=6) (k:=5) (mask:=mask) (G:=127/24)
    (c:=chart) (s:=units) (v':=nearPairs) (L:=added) (F:=localData)
    (by unfold limited chart; decide) hc hn (by norm_num) hd
    (by norm_num [b]) (by norm_num [R]) tested
    start_ok added_ok (by norm_num [units,p,Units.limit]) ?_ degree_ok ?_ sizes ?_ ?_ recovered steps rest
    (start_barrier (U:=U) (k:=8640) (by decide) (by norm_num)
      (by constructor <;> norm_num [M])) ?_ hg hψ
  · refine ⟨row0,added.tail,rfl,⟨rfl,rfl,?_⟩,?_⟩
    · intro z
      rw [show table row0.x = unfolded by decide +kernel]
      exact wide_eq hn z
    rw [show sumPlan units (xs [row0]) = 36961993928 by decide +kernel,stake,val]
    norm_num [cash,unit,p,Q]
  · norm_num [units,Units.limit,rate,nearPairs,Weighted.Wide5.nearPairs,U]
  · norm_num [cash,unit,a]
  · norm_num [cash,unit,b]
  norm_num [cash,unit,expense,cumulative,ceiling,R,V,M,U,rate,startRate,nearPairs,Weighted.Wide5.nearPairs]

end Wide6High

theorem for_positive_counted {n : ℕ} {g : ℝ} (hn : 0 < n) (hg : 253/48 ≤ g)
    {X : Wave (box n g)} (hX : Ground (box n g) X) :
    RayleighGap (box n g) X (g-41/8) := by
  by_cases h : n = 1
  · subst n
    exact Small6First.lower ⟨by decide, fun _ => rfl⟩ hn hg hX
  have hc : Wide6.chart.Fits n := by
    simp [Wide6.chart,Wide5.chart,Chart.Fits,side]
    omega
  exact Wide6First.lower hc hn hg hX

theorem for_positive_counted_sharp {n : ℕ} {g : ℝ} (hn : 0 < n) (hg : 127/24 ≤ g)
    {X : Wave (box n g)} (hX : Ground (box n g) X) :
    RayleighGap (box n g) X (g-939/200) := by
  by_cases h : n = 1
  · subst n
    exact Small6High.lower ⟨by decide, fun _ => rfl⟩ hn hg hX
  have hc : Wide6.chart.Fits n := by
    simp [Wide6.chart,Wide5.chart,Chart.Fits,side]
    omega
  exact Wide6High.lower hc hn hg hX

end Bilayer.Triplet.Cluster.Paths

namespace Bilayer.Triplet
open Translation

theorem gap_counted {g : ℝ} (hg : 253/48 ≤ g) : UniformGap g (g-41/8) := by
  intro n x hx
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    intro v hv
    have hm := scaled_bound (n:=0) (by unfold cost; norm_num; linarith) hx v hv
    exact (mul_le_mul_of_nonneg_right (by unfold cost; norm_num; linarith) (mass_nonneg v)).trans hm
  exact Cluster.Paths.for_positive_counted h hg hx

theorem gap_counted_sharp {g : ℝ} (hg : 127/24 ≤ g) : UniformGap g (g-939/200) := by
  intro n x hx
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    intro v hv
    have hm := scaled_bound (n:=0) (by unfold cost; norm_num; linarith) hx v hv
    exact (mul_le_mul_of_nonneg_right (by unfold cost; norm_num; linarith) (mass_nonneg v)).trans hm
  exact Cluster.Paths.for_positive_counted_sharp h hg hx

end Bilayer.Triplet
