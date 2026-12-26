module

public import Bilayer.Contour.Verify.Criterion
public import Bilayer.Contour.Verify.Ticket
public import Bilayer.Contour.Expense.Sizes
public import Bilayer.Seventh.Points
public import Bilayer.Seventh.Expense.Low
public import Bilayer.Stamp.WindBind

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Paths Diagram.Slices


namespace Contour
open Long (lo hi pos' neg')
open Diagram.Slices.Wide7 Diagram.Overlap

set_option maxRecDepth 30000

theorem assemble
    (recovered : LocalMatch 6 localData (kernelPlan 7 stock))
    (steps : ∀ j ≤ 7, Compact.Represents chart (panels stock result j) (Wide7.coefficients j))
    (funded : Blend.Billed Slices.Contour.units Wide7.coefficients 7 Slices.Contour.bill)
    (rest : sumPlan Slices.Contour.units (reject 7 mask (response' 7 6 localData stock)) ≤ Slices.Contour.restBill)
    {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 242/48 ≤ g)
    (ha : Charted n lo hi)
    (hp : Packets.Verified measure pos' lo hi 5 tailCap coupon)
    (hq : Packets.Verified measure neg' hi lo 5 tailCap coupon)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-939/200) := by
  have hd : Domain Slices.Contour.units z₀ (1/(48*(242/48))) := by
    refine ⟨zpos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,Slices.Contour.units,Units.share]
    all_goals norm_num [Slices.Contour.units,Units.limit]
  refine Diagram.Overlap.gap_contour (f:=Slices.Contour.bill) (r':=Slices.Contour.restBill) (rows:=Wide7.coefficients) (m:=7) (k:=6) (mask:=mask)
    (c:=chart) (s:=Slices.Contour.units) (v':=nearPairs) (L:=added) (F:=localData)
    (sc:=measure)
    (b:=coupon) (e:=tailCap) (h:=5)
    (by unfold limited chart; decide) hc hn (by norm_num [G]) hd
    start_ok added_ok (by norm_num [Slices.Contour.units,p,Units.limit]) ?_ degree_ok ?_ Slices.Contour.sizes ?_ ?_ recovered steps funded rest
    (start_barrier (U:=U) (k:=8640) (by decide) (by norm_num [G])
      (by constructor <;> norm_num [M])) ?_ ?_ ?_ (fun _ h => h) (by norm_num [measure,Units.limit]) ha hp hq covers_all hg hψ
  · refine ⟨row0,added.tail,rfl,⟨rfl,rfl,?_⟩,?_⟩
    · intro z
      rw [show table row0.x = unfolded by decide +kernel]
      exact wide_eq hn z
    rw [show sumPlan Slices.Contour.units (xs [row0]) = 40128406532 by decide +kernel,stake,val]
    norm_num [cash,unit,p,Q]
  · norm_num [Slices.Contour.units,Units.limit,rate,nearPairs,Wide6.nearPairs,Weighted.Wide5.nearPairs,U]
  · norm_num [cash,unit,a,Slices.Contour.firstBill]
  · norm_num [cash,unit,b,Slices.Contour.jointBill]
  all_goals norm_num [G,innerR,contactV,cash,unit,Slices.Contour.bill,Slices.Contour.restBill,R,V,M,U,rate,startRate,nearPairs,Wide6.nearPairs,Weighted.Wide5.nearPairs]

end Contour

end Bilayer.Triplet.Cluster.Stamp
