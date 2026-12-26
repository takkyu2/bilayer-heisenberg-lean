module

public import Bilayer.Slices.Criterion
public import Bilayer.Slices.Small6EarlyRule
public import Bilayer.Slices.Small6EarlyPrice
public import Bilayer.Slices.Wide6EarlyRule
public import Bilayer.Slices.Wide6EarlyPrice
public import Bilayer.Slices.Small6ClearRule
public import Bilayer.Slices.Small6ClearPrice
public import Bilayer.Slices.Wide6ClearRule
public import Bilayer.Slices.Wide6ClearPrice

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Diagram.Slices


/-! # The sixth-order estimates for all positive even side lengths -/

set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

namespace Small6Early
open Diagram.Slices.Small6 Diagram.Slices.Small6.Early


theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 253/48 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-21/4) := by
  have hd : Domain units z₀ (1/(48*(253/48))) := by
    refine ⟨pos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine gap_mask (f:=ceiling) (m:=6) (k:=5) (mask:=mask) (G:=253/48)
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

end Small6Early

namespace Wide6Early
open Diagram.Slices.Wide6 Diagram.Slices.Wide6.Early


theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 253/48 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-21/4) := by
  have hd : Domain units z₀ (1/(48*(253/48))) := by
    refine ⟨pos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine gap_mask (f:=ceiling) (m:=6) (k:=5) (mask:=mask) (G:=253/48)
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

end Wide6Early

namespace Small6Clear
open Diagram.Slices.Small6 Diagram.Slices.Small6.Clear


theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 87/16 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-939/200) := by
  have hd : Domain units z₀ (1/(48*(87/16))) := by
    refine ⟨pos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine gap_mask (f:=ceiling) (m:=6) (k:=5) (mask:=mask) (G:=87/16)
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
    rw [show sumPlan units (xs [row0]) = 37542608010 by decide +kernel,stake,val]
    norm_num [cash,unit,p,Q]
  · norm_num [units,Units.limit,rate,nearPairs,Weighted.Small5.nearPairs,U]
  · norm_num [cash,unit,a]
  · norm_num [cash,unit,b]
  norm_num [cash,unit,expense,cumulative,ceiling,R,V,M,U,rate,startRate,nearPairs,Weighted.Small5.nearPairs]

end Small6Clear

namespace Wide6Clear
open Diagram.Slices.Wide6 Diagram.Slices.Wide6.Clear


theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 87/16 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-939/200) := by
  have hd : Domain units z₀ (1/(48*(87/16))) := by
    refine ⟨pos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine gap_mask (f:=ceiling) (m:=6) (k:=5) (mask:=mask) (G:=87/16)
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
    rw [show sumPlan units (xs [row0]) = 37542608012 by decide +kernel,stake,val]
    norm_num [cash,unit,p,Q]
  · norm_num [units,Units.limit,rate,nearPairs,Weighted.Wide5.nearPairs,U]
  · norm_num [cash,unit,a]
  · norm_num [cash,unit,b]
  norm_num [cash,unit,expense,cumulative,ceiling,R,V,M,U,rate,startRate,nearPairs,Weighted.Wide5.nearPairs]

end Wide6Clear

theorem for_positive_six {n : ℕ} {g : ℝ} (hn : 0 < n) (hg : 253/48 ≤ g)
    {X : Wave (box n g)} (hX : Ground (box n g) X) :
    RayleighGap (box n g) X (g-21/4) := by
  by_cases h : n = 1
  · subst n
    exact Small6Early.lower ⟨by decide, fun _ => rfl⟩ hn hg hX
  have hc : Wide6.chart.Fits n := by
    simp [Wide6.chart,Wide5.chart,Chart.Fits,side]
    omega
  exact Wide6Early.lower hc hn hg hX

theorem for_positive_six_sharp {n : ℕ} {g : ℝ} (hn : 0 < n) (hg : 87/16 ≤ g)
    {X : Wave (box n g)} (hX : Ground (box n g) X) :
    RayleighGap (box n g) X (g-939/200) := by
  by_cases h : n = 1
  · subst n
    exact Small6Clear.lower ⟨by decide, fun _ => rfl⟩ hn hg hX
  have hc : Wide6.chart.Fits n := by
    simp [Wide6.chart,Wide5.chart,Chart.Fits,side]
    omega
  exact Wide6Clear.lower hc hn hg hX

end Bilayer.Triplet.Cluster.Paths

namespace Bilayer.Triplet
open Translation

theorem gap_six {g : ℝ} (hg : 253/48 ≤ g) : UniformGap g (g-21/4) := by
  intro n x hx
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    intro v hv
    have hm := scaled_bound (n:=0) (by unfold cost; norm_num; linarith) hx v hv
    exact (mul_le_mul_of_nonneg_right (by unfold cost; norm_num; linarith) (mass_nonneg v)).trans hm
  exact Cluster.Paths.for_positive_six h hg hx

theorem gap_six_sharp {g : ℝ} (hg : 87/16 ≤ g) : UniformGap g (g-939/200) := by
  intro n x hx
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    intro v hv
    have hm := scaled_bound (n:=0) (by unfold cost; norm_num; linarith) hx v hv
    exact (mul_le_mul_of_nonneg_right (by unfold cost; norm_num; linarith) (mass_nonneg v)).trans hm
  exact Cluster.Paths.for_positive_six_sharp h hg hx

end Bilayer.Triplet
