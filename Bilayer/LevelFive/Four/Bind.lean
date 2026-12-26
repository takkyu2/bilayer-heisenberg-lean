module

public import Bilayer.LevelFive.Short.Criterion
public import Bilayer.LevelFive.Four.Ticket
public import Bilayer.LevelFive.Short.Price
public import Bilayer.LevelFive.Short.Tail
public import Bilayer.LevelFive.Short.Sizes

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Paths Diagram.Slices


namespace Pocket
open Diagram.Slices.Small6 Diagram.Slices.Small6.Pocket

set_option maxRecDepth 30000

theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 5 ≤ g)
    (ha : Charted n lo hi)
    (hp : Packets.Verified measure pos lo hi 5 tailCap coupon)
    (hq : Packets.Verified measure neg hi lo 5 tailCap coupon)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-939/200) := by
  have hd : Domain units z₀ (1/(48*(5))) := by
    refine ⟨zpos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,measure,Units.share]
    all_goals norm_num [units,measure,Units.limit]
  refine Diagram.Overlap.gap_four_five (f:=Small6.Pocket.allowance) (rows:=Small6.Short.coefficients) (m:=6) (k:=5) (mask:=mask) (G:=5)
    (c:=chart) (s:=units) (v':=nearPairs) (L:=added) (F:=localData) (benefit:=gain)
    (sc:=measure)
    (b:=coupon) (e:=tailCap) (h:=5)
    (by unfold limited chart; decide) hc hn (by norm_num) hd
    (by norm_num [b]) (by norm_num [R]) tested
    start_ok added_ok (by norm_num [units,measure,p,Units.limit]) ?_ degree_ok ?_ sizes ?_ ?_ recovered Short.steps funded Small6.Pocket.allowed rest
    (start_barrier (U:=U) (k:=17280) (by decide) (by norm_num)
      (by constructor <;> norm_num [M])) ?_ (fun _ h => h) (by norm_num [measure,Units.limit]) ha hp hq covers_all hg hψ
  · refine ⟨row0,added.tail,rfl,⟨rfl,rfl,?_⟩,?_⟩
    · intro z
      rw [show table row0.x = folded by decide +kernel]
      exact folded_eq hn hc z
    rw [show sumPlan units (xs [row0]) = 42000000006 by decide +kernel,stake,val]
    norm_num [cash,unit,p,Q]
  · norm_num [units,measure,Units.limit,rate,nearPairs,Weighted.Small5.nearPairs,U]
  · change cash (sumPlan units (xs [row0])) + cash 31991127437 ≤ a
    rw [show sumPlan units (xs [row0]) = 42000000006 by decide +kernel]
    norm_num [cash,unit,a]
  · norm_num [cash,unit,b]
  norm_num [cash,unit,Small6.Pocket.allowance,Small6.Pocket.rejected,R,V,M,U,rate,startRate,nearPairs,Weighted.Small5.nearPairs]

end Pocket

end Bilayer.Triplet.Cluster.Stamp
