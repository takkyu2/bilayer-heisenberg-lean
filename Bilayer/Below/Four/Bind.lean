module

public import Bilayer.Below.Contact.FoldedPaid
public import Bilayer.Below.Four.Criterion
public import Bilayer.Below.Four.Ticket
public import Bilayer.Below.Short.Price
public import Bilayer.Below.Short.Tail
public import Bilayer.Below.Short.Sizes

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Paths Diagram.Slices


namespace InnerFour
open Diagram.Slices.Small6 Diagram.Slices.Small6.InnerFour

set_option maxRecDepth 30000

theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 49752/10000 ≤ g)
    (ha : Charted n lo hi)
    (hp : Packets.Verified measure pos lo hi 5 tailCap coupon)
    (hq : Packets.Verified measure neg hi lo 5 tailCap coupon)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-939/200) := by
  have hd : Domain units z₀ (1/(48*(239/48))) := by
    refine ⟨zpos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,measure,Units.share]
    all_goals norm_num [units,measure,Units.limit]
  refine Diagram.Overlap.gap_inner_four (f:=Small6.InnerFour.allowance) (rows:=Small6.Short.coefficients) (m:=6) (k:=5) (mask:=mask) (r:=6)
    (c:=chart) (s:=units) (v':=nearPairs) (L:=added) (F:=localData)
    (sc:=measure)
    (b:=coupon) (e:=tailCap) (h:=5)
    (by unfold limited chart; decide) hc hn (by norm_num [G]) hd
    start_ok added_ok (by norm_num [units,measure,p,Units.limit]) ?_ degree_ok ?_ sizes ?_ ?_ recovered Short.steps funded Small6.InnerFour.allowed rest
    (start_barrier (U:=U) (k:=17280) (by decide) (by norm_num [G])
      (by constructor <;> norm_num [M])) ?_ ?_ ?_ (fun _ h => h) (by norm_num [measure,Units.limit]) ha hp hq
      Contact.Folded.forward_paid Contact.Folded.reverse_paid covers_all hg hψ
  · refine ⟨row0,added.tail,rfl,⟨rfl,rfl,?_⟩,?_⟩
    · intro z
      rw [show table row0.x = folded by decide +kernel]
      exact folded_eq hn hc z
    rw [show sumPlan units (xs [row0]) = 42352199718 by decide +kernel,stake,val]
    norm_num [cash,unit,p,Q]
  · norm_num [units,measure,Units.limit,rate,nearPairs,Weighted.Small5.nearPairs,U]
  · change cash (sumPlan units (xs [row0])) + cash 32492652397 ≤ a
    rw [show sumPlan units (xs [row0]) = 42352199718 by decide +kernel]
    norm_num [cash,unit,a]
  · norm_num [cash,unit,b]
  all_goals norm_num [G,innerR,contactV,cash,unit,Small6.InnerFour.allowance,Small6.InnerFour.provision,R,V,M,U,rate,startRate,nearPairs,Weighted.Small5.nearPairs]

end InnerFour

end Bilayer.Triplet.Cluster.Stamp
