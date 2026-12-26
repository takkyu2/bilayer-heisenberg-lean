module

public import Bilayer.Seventh.Verify.Criterion
public import Bilayer.Seventh.Verify.Ticket
public import Bilayer.Seventh.Tables.Wide7Sizes
public import Bilayer.Seventh.Expense.Low
public import Bilayer.Stamp.WindBind

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Paths Diagram.Slices


namespace Long
open Diagram.Slices.Wide7 Diagram.Overlap

set_option maxRecDepth 30000

theorem assemble
    (recovered : LocalMatch 6 localData (kernelPlan 7 stock))
    (steps : ∀ j ≤ 7, Compact.Represents chart (panels stock result j) (Wide7.coefficients j))
    (funded : Blend.Billed units Wide7.coefficients 7 Wide7.bill)
    (rest : sumPlan units (reject 7 mask (response' 7 6 localData stock)) ≤ restBill)
    {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 488/96 ≤ g)
    (ha : Charted n lo hi)
    (hp : Verified measure pos' lo hi 5 tailCap coupon)
    (hq : Verified measure neg' hi lo 5 tailCap coupon)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-939/200) := by
  have hd : Domain units z₀ (1/(48*(488/96))) := by
    refine ⟨zpos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,units,Units.share]
    all_goals norm_num [units,Units.limit]
  refine Diagram.Overlap.gap_seventh (f:=Wide7.bill) (r':=restBill) (rows:=Wide7.coefficients) (m:=7) (k:=6) (mask:=mask)
    (c:=chart) (s:=units) (v':=nearPairs) (L:=added) (F:=localData)
    (sc:=measure)
    (b:=coupon) (e:=tailCap) (h:=5)
    (by unfold limited chart; decide) hc hn (by norm_num [G]) hd
    start_ok added_ok (by norm_num [units,p,Units.limit]) ?_ degree_ok ?_ sizes ?_ ?_ recovered steps funded rest
    (start_barrier (U:=U) (k:=8640) (by decide) (by norm_num [G])
      (by constructor <;> norm_num [M])) ?_ ?_ (fun _ h => h) (by norm_num [measure,Units.limit]) ha hp hq covers_all hg hψ
  · refine ⟨row0,added.tail,rfl,⟨rfl,rfl,?_⟩,?_⟩
    · intro z
      rw [show table row0.x = unfolded by decide +kernel]
      exact wide_eq hn z
    rw [show sumPlan units (xs [row0]) = 39473259884 by decide +kernel,stake,val]
    norm_num [cash,unit,p,Q]
  · norm_num [units,Units.limit,rate,nearPairs,Wide6.nearPairs,Weighted.Wide5.nearPairs,U]
  · norm_num [cash,unit,a,firstBill]
  · norm_num [cash,unit,b,jointBill]
  all_goals norm_num [G,innerR,contactV,cash,unit,Wide7.bill,restBill,R,V,M,U,rate,startRate,nearPairs,Wide6.nearPairs,Weighted.Wide5.nearPairs]

end Long

end Bilayer.Triplet.Cluster.Stamp
