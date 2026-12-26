module

public import Bilayer.Stamp.Criterion
public import Bilayer.Stamp.EastTicket
public import Bilayer.Stamp.Residual.Wide6PathBPrice
public import Bilayer.Stamp.Residual.Wide6PathBTail
public import Bilayer.Stamp.Residual.Wide6PathBSizes

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Paths Diagram.Slices


namespace East
open Diagram.Slices.Wide6 Diagram.Slices.Wide6.PathB

set_option maxRecDepth 30000

theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 494/96 ≤ g)
    (ha : Charted n Wind.lo Wind.hi)
    (hp : Verified Wind.measure Wind.pos Wind.lo Wind.hi 5 Wind.tailCap Wind.coupon)
    (hq : Verified Wind.measure Wind.neg Wind.hi Wind.lo 5 Wind.tailCap Wind.coupon)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-939/200) := by
  have hd : Domain units z₀ (1/(48*(494/96))) := by
    refine ⟨zpos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine Diagram.Overlap.gap_stamp (f:=ceiling) (m:=6) (k:=5) (mask:=mask) (G:=494/96)
    (c:=chart) (s:=units) (v':=nearPairs) (L:=added) (F:=localData) (benefit:=gain)
    (sc:=Wind.measure)
    (b:=Wind.coupon) (e:=Wind.tailCap) (h:=5)
    (by unfold limited chart; decide) hc hn (by norm_num) hd
    (by norm_num [b]) (by norm_num [R]) tested
    start_ok added_ok (by norm_num [units,p,Units.limit]) ?_ degree_ok ?_ sizes ?_ ?_ recovered steps rest
    (start_barrier (U:=U) (k:=8640) (by decide) (by norm_num)
      (by constructor <;> norm_num [M])) ?_ ?align (by norm_num [Wind.measure,Units.limit]) ha hp hq covers_all hg hψ
  case align =>
    intro x hx
    refine ⟨hx.pos,hx.val,hx.p,hx.qpos,by norm_num [Wind.measure],hx.nonneg,?_⟩
    exact hx.le.trans (by norm_num [units,Wind.measure,Units.limit])
  · refine ⟨row0,added.tail,rfl,⟨rfl,rfl,?_⟩,?_⟩
    · intro z
      rw [show table row0.x = unfolded by decide +kernel]
      exact wide_eq hn z
    rw [show sumPlan units (xs [row0]) = 39086692128 by decide +kernel,stake,val]
    norm_num [cash,unit,p,Q]
  · norm_num [units,Units.limit,rate,nearPairs,Weighted.Wide5.nearPairs,U]
  · norm_num [cash,unit,a]
  · norm_num [cash,unit,b]
  norm_num [cash,unit,expense,cumulative,ceiling,R,V,M,U,rate,startRate,nearPairs,Weighted.Wide5.nearPairs]

end East

end Bilayer.Triplet.Cluster.Stamp
