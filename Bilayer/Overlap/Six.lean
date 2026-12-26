module

public import Bilayer.Overlap.Criterion
public import Bilayer.Overlap.Small6StartRule
public import Bilayer.Overlap.Small6StartSizes
public import Bilayer.Overlap.Small6StartTail
public import Bilayer.Overlap.Small6StartPrice
public import Bilayer.Overlap.Wide6StartRule
public import Bilayer.Overlap.Wide6StartSizes
public import Bilayer.Overlap.Wide6StartTail
public import Bilayer.Overlap.Wide6StartPrice
public import Bilayer.Overlap.Small6FineRule
public import Bilayer.Overlap.Small6FineSizes
public import Bilayer.Overlap.Small6FineTail
public import Bilayer.Overlap.Small6FinePrice
public import Bilayer.Overlap.Wide6FineRule
public import Bilayer.Overlap.Wide6FineSizes
public import Bilayer.Overlap.Wide6FineTail
public import Bilayer.Overlap.Wide6FinePrice

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Diagram.Slices


/-! # Grouping the four-rung terms for all positive even side lengths -/

set_option maxRecDepth 30000

namespace Small6Start
open Diagram.Slices.Small6 Diagram.Slices.Small6.Start


theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 125/24 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-5) := by
  have hd : Domain units z₀ (1/(48*(125/24))) := by
    refine ⟨pos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine Diagram.Overlap.gap_overlap (f:=ceiling) (m:=6) (k:=5) (mask:=mask) (G:=125/24)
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
    rw [show sumPlan units (xs [row0]) = 38154240006 by decide +kernel,stake,val]
    norm_num [cash,unit,p,Q]
  · norm_num [units,Units.limit,rate,nearPairs,Weighted.Small5.nearPairs,U]
  · norm_num [cash,unit,a]
  · norm_num [cash,unit,b]
  norm_num [cash,unit,expense,cumulative,ceiling,R,V,M,U,rate,startRate,nearPairs,Weighted.Small5.nearPairs]

end Small6Start

namespace Wide6Start
open Diagram.Slices.Wide6 Diagram.Slices.Wide6.Start


theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 125/24 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-5) := by
  have hd : Domain units z₀ (1/(48*(125/24))) := by
    refine ⟨pos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine Diagram.Overlap.gap_overlap (f:=ceiling) (m:=6) (k:=5) (mask:=mask) (G:=125/24)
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
    rw [show sumPlan units (xs [row0]) = 38154240008 by decide +kernel,stake,val]
    norm_num [cash,unit,p,Q]
  · norm_num [units,Units.limit,rate,nearPairs,Weighted.Wide5.nearPairs,U]
  · norm_num [cash,unit,a]
  · norm_num [cash,unit,b]
  norm_num [cash,unit,expense,cumulative,ceiling,R,V,M,U,rate,startRate,nearPairs,Weighted.Wide5.nearPairs]

end Wide6Start

namespace Small6Fine
open Diagram.Slices.Small6 Diagram.Slices.Small6.Fine


theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 167/32 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-939/200) := by
  have hd : Domain units z₀ (1/(48*(167/32))) := by
    refine ⟨pos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine Diagram.Overlap.gap_overlap (f:=ceiling) (m:=6) (k:=5) (mask:=mask) (G:=167/32)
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
    rw [show sumPlan units (xs [row0]) = 38002079676 by decide +kernel,stake,val]
    norm_num [cash,unit,p,Q]
  · norm_num [units,Units.limit,rate,nearPairs,Weighted.Small5.nearPairs,U]
  · norm_num [cash,unit,a]
  · norm_num [cash,unit,b]
  norm_num [cash,unit,expense,cumulative,ceiling,R,V,M,U,rate,startRate,nearPairs,Weighted.Small5.nearPairs]

end Small6Fine

namespace Wide6Fine
open Diagram.Slices.Wide6 Diagram.Slices.Wide6.Fine


theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 167/32 ≤ g)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-939/200) := by
  have hd : Domain units z₀ (1/(48*(167/32))) := by
    refine ⟨pos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine Diagram.Overlap.gap_overlap (f:=ceiling) (m:=6) (k:=5) (mask:=mask) (G:=167/32)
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
    rw [show sumPlan units (xs [row0]) = 38002079676 by decide +kernel,stake,val]
    norm_num [cash,unit,p,Q]
  · norm_num [units,Units.limit,rate,nearPairs,Weighted.Wide5.nearPairs,U]
  · norm_num [cash,unit,a]
  · norm_num [cash,unit,b]
  norm_num [cash,unit,expense,cumulative,ceiling,R,V,M,U,rate,startRate,nearPairs,Weighted.Wide5.nearPairs]

end Wide6Fine

theorem for_positive_overlap {n : ℕ} {g : ℝ} (hn : 0 < n) (hg : 125/24 ≤ g)
    {X : Wave (box n g)} (hX : Ground (box n g) X) :
    RayleighGap (box n g) X (g-5) := by
  by_cases h : n = 1
  · subst n
    exact Small6Start.lower ⟨by decide, fun _ => rfl⟩ hn hg hX
  have hc : Wide6.chart.Fits n := by
    simp [Wide6.chart,Wide5.chart,Chart.Fits,side]
    omega
  exact Wide6Start.lower hc hn hg hX

theorem for_positive_overlap_sharp {n : ℕ} {g : ℝ} (hn : 0 < n) (hg : 167/32 ≤ g)
    {X : Wave (box n g)} (hX : Ground (box n g) X) :
    RayleighGap (box n g) X (g-939/200) := by
  by_cases h : n = 1
  · subst n
    exact Small6Fine.lower ⟨by decide, fun _ => rfl⟩ hn hg hX
  have hc : Wide6.chart.Fits n := by
    simp [Wide6.chart,Wide5.chart,Chart.Fits,side]
    omega
  exact Wide6Fine.lower hc hn hg hX

end Bilayer.Triplet.Cluster.Paths

namespace Bilayer.Triplet
open Translation

theorem gap_overlap {g : ℝ} (hg : 125/24 ≤ g) : UniformGap g (g-5) := by
  intro n x hx
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    intro v hv
    have hm := scaled_bound (n:=0) (by unfold cost; norm_num; linarith) hx v hv
    exact (mul_le_mul_of_nonneg_right (by unfold cost; norm_num; linarith) (mass_nonneg v)).trans hm
  exact Cluster.Paths.for_positive_overlap h hg hx

theorem gap_overlap_sharp {g : ℝ} (hg : 167/32 ≤ g) : UniformGap g (g-939/200) := by
  intro n x hx
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    intro v hv
    have hm := scaled_bound (n:=0) (by unfold cost; norm_num; linarith) hx v hv
    exact (mul_le_mul_of_nonneg_right (by unfold cost; norm_num; linarith) (mass_nonneg v)).trans hm
  exact Cluster.Paths.for_positive_overlap_sharp h hg hx

end Bilayer.Triplet
