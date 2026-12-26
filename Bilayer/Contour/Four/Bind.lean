module

public import Bilayer.Contour.Short.Criterion
public import Bilayer.Contour.Four.Ticket
public import Bilayer.Contour.Short.Price
public import Bilayer.Contour.Short.Tail
public import Bilayer.Contour.Short.Sizes

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Paths Diagram.Slices


namespace ShortBox
open Diagram.Slices.Small6 Diagram.Slices.Small6.Short

set_option maxRecDepth 30000

theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 242/48 ≤ g)
    (ha : Charted n lo hi)
    (hp : Packets.Verified measure pos lo hi 5 tailCap coupon)
    (hq : Packets.Verified measure neg hi lo 5 tailCap coupon)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-939/200) := by
  have hd : Domain units z₀ (1/(48*(242/48))) := by
    refine ⟨zpos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,measure,Units.share]
    all_goals norm_num [units,measure,Units.limit]
  refine Diagram.Overlap.gap_packets (f:=Small6.Short.allowance) (rows:=Small6.Short.coefficients) (m:=6) (k:=5) (mask:=mask) (G:=242/48)
    (c:=chart) (s:=units) (v':=nearPairs) (L:=added) (F:=localData) (benefit:=gain)
    (sc:=measure)
    (b:=coupon) (e:=tailCap) (h:=5)
    (by unfold limited chart; decide) hc hn (by norm_num) hd
    (by norm_num [b]) (by norm_num [R]) tested
    start_ok added_ok (by norm_num [units,measure,p,Units.limit]) ?_ degree_ok ?_ sizes ?_ ?_ recovered steps funded rest
    (start_barrier (U:=U) (k:=17280) (by decide) (by norm_num)
      (by constructor <;> norm_num [M])) ?_ (fun _ h => h) (by norm_num [measure,Units.limit]) ha hp hq covers_all hg hψ
  · refine ⟨row0,added.tail,rfl,⟨rfl,rfl,?_⟩,?_⟩
    · intro z
      rw [show table row0.x = folded by decide +kernel]
      exact folded_eq hn hc z
    rw [show sumPlan units (xs [row0]) = 41308653786 by decide +kernel,stake,val]
    norm_num [cash,unit,p,Q]
  · norm_num [units,measure,Units.limit,rate,nearPairs,Weighted.Small5.nearPairs,U]
  · norm_num [cash,unit,a]
  · norm_num [cash,unit,b]
  norm_num [cash,unit,Small6.Short.allowance,R,V,M,U,rate,startRate,nearPairs,Weighted.Small5.nearPairs]

end ShortBox

end Bilayer.Triplet.Cluster.Stamp
