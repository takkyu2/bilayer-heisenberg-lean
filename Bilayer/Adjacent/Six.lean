module

public import Bilayer.Adjacent.Criterion
public import Bilayer.Adjacent.Small6LinkRule
public import Bilayer.Adjacent.Small6LinkSizes
public import Bilayer.Adjacent.Small6LinkTail
public import Bilayer.Adjacent.Small6LinkPrice
public import Bilayer.Adjacent.Wide6LinkRule
public import Bilayer.Adjacent.Wide6LinkSizes
public import Bilayer.Adjacent.Wide6LinkTail
public import Bilayer.Adjacent.Wide6LinkPrice
public import Bilayer.Adjacent.Small6EdgeRule
public import Bilayer.Adjacent.Small6EdgeSizes
public import Bilayer.Adjacent.Small6EdgeTail
public import Bilayer.Adjacent.Small6EdgePrice
public import Bilayer.Adjacent.Wide6EdgeRule
public import Bilayer.Adjacent.Wide6EdgeSizes
public import Bilayer.Adjacent.Wide6EdgeTail
public import Bilayer.Adjacent.Wide6EdgePrice

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Diagram.Slices


/-! # Charging occupied neighbours only once for all positive even side lengths -/

set_option maxRecDepth 30000

namespace Small6Link
open Diagram.Slices.Small6 Diagram.Slices.Small6.Link


theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 497/96 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-517/100) := by
  have hd : Domain units z₀ (1/(48*(497/96))) := by
    refine ⟨pos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine Diagram.Overlap.gap_adjacent (f:=ceiling) (m:=6) (k:=5) (mask:=mask) (G:=497/96)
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
    rw [show sumPlan units (xs [row0]) = 37496933316 by decide +kernel,stake,val]
    norm_num [cash,unit,p,Q]
  · norm_num [units,Units.limit,rate,nearPairs,Weighted.Small5.nearPairs,U]
  · norm_num [cash,unit,a]
  · norm_num [cash,unit,b]
  norm_num [cash,unit,expense,cumulative,ceiling,R,V,M,U,rate,startRate,nearPairs,Weighted.Small5.nearPairs]

end Small6Link

namespace Wide6Link
open Diagram.Slices.Wide6 Diagram.Slices.Wide6.Link


theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 497/96 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-517/100) := by
  have hd : Domain units z₀ (1/(48*(497/96))) := by
    refine ⟨pos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine Diagram.Overlap.gap_adjacent (f:=ceiling) (m:=6) (k:=5) (mask:=mask) (G:=497/96)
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
    rw [show sumPlan units (xs [row0]) = 37496933316 by decide +kernel,stake,val]
    norm_num [cash,unit,p,Q]
  · norm_num [units,Units.limit,rate,nearPairs,Weighted.Wide5.nearPairs,U]
  · norm_num [cash,unit,a]
  · norm_num [cash,unit,b]
  norm_num [cash,unit,expense,cumulative,ceiling,R,V,M,U,rate,startRate,nearPairs,Weighted.Wide5.nearPairs]

end Wide6Link

namespace Small6Edge
open Diagram.Slices.Small6 Diagram.Slices.Small6.Edge


theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 997/192 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-939/200) := by
  have hd : Domain units z₀ (1/(48*(997/192))) := by
    refine ⟨pos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine Diagram.Overlap.gap_adjacent (f:=ceiling) (m:=6) (k:=5) (mask:=mask) (G:=997/192)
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
    rw [show sumPlan units (xs [row0]) = 37271614242 by decide +kernel,stake,val]
    norm_num [cash,unit,p,Q]
  · norm_num [units,Units.limit,rate,nearPairs,Weighted.Small5.nearPairs,U]
  · norm_num [cash,unit,a]
  · norm_num [cash,unit,b]
  norm_num [cash,unit,expense,cumulative,ceiling,R,V,M,U,rate,startRate,nearPairs,Weighted.Small5.nearPairs]

end Small6Edge

namespace Wide6Edge
open Diagram.Slices.Wide6 Diagram.Slices.Wide6.Edge


theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 997/192 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-939/200) := by
  have hd : Domain units z₀ (1/(48*(997/192))) := by
    refine ⟨pos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine Diagram.Overlap.gap_adjacent (f:=ceiling) (m:=6) (k:=5) (mask:=mask) (G:=997/192)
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
    rw [show sumPlan units (xs [row0]) = 37271614244 by decide +kernel,stake,val]
    norm_num [cash,unit,p,Q]
  · norm_num [units,Units.limit,rate,nearPairs,Weighted.Wide5.nearPairs,U]
  · norm_num [cash,unit,a]
  · norm_num [cash,unit,b]
  norm_num [cash,unit,expense,cumulative,ceiling,R,V,M,U,rate,startRate,nearPairs,Weighted.Wide5.nearPairs]

end Wide6Edge

theorem for_positive_adjacent {n : ℕ} {g : ℝ} (hn : 0 < n) (hg : 497/96 ≤ g)
    {X : Wave (box n g)} (hX : Ground (box n g) X) :
    RayleighGap (box n g) X (g-517/100) := by
  by_cases h : n = 1
  · subst n
    exact Small6Link.lower ⟨by decide, fun _ => rfl⟩ hn hg hX
  have hc : Wide6.chart.Fits n := by
    simp [Wide6.chart,Wide5.chart,Chart.Fits,side]
    omega
  exact Wide6Link.lower hc hn hg hX

theorem for_positive_adjacent_sharp {n : ℕ} {g : ℝ} (hn : 0 < n) (hg : 997/192 ≤ g)
    {X : Wave (box n g)} (hX : Ground (box n g) X) :
    RayleighGap (box n g) X (g-939/200) := by
  by_cases h : n = 1
  · subst n
    exact Small6Edge.lower ⟨by decide, fun _ => rfl⟩ hn hg hX
  have hc : Wide6.chart.Fits n := by
    simp [Wide6.chart,Wide5.chart,Chart.Fits,side]
    omega
  exact Wide6Edge.lower hc hn hg hX

end Bilayer.Triplet.Cluster.Paths

namespace Bilayer.Triplet
open Translation

theorem gap_adjacent {g : ℝ} (hg : 497/96 ≤ g) : UniformGap g (g-517/100) := by
  intro n x hx
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    intro v hv
    have hm := scaled_bound (n:=0) (by unfold cost; norm_num; linarith) hx v hv
    exact (mul_le_mul_of_nonneg_right (by unfold cost; norm_num; linarith) (mass_nonneg v)).trans hm
  exact Cluster.Paths.for_positive_adjacent h hg hx

theorem gap_adjacent_sharp {g : ℝ} (hg : 997/192 ≤ g) : UniformGap g (g-939/200) := by
  intro n x hx
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    intro v hv
    have hm := scaled_bound (n:=0) (by unfold cost; norm_num; linarith) hx v hv
    exact (mul_le_mul_of_nonneg_right (by unfold cost; norm_num; linarith) (mass_nonneg v)).trans hm
  exact Cluster.Paths.for_positive_adjacent_sharp h hg hx

end Bilayer.Triplet
