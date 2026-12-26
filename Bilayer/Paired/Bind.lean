module

public import Bilayer.Paired.Verify.Criterion
public import Bilayer.Paired.Verify.Ticket
public import Bilayer.Blend.Price
public import Bilayer.Paired.Expense.Base
public import Bilayer.Seventh.Points
public import Bilayer.Seventh.Expense.Low
public import Bilayer.Stamp.WindBind

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Paths Diagram.Slices


namespace Paired
open Long (lo hi pos' neg')
open Diagram.Slices.Wide7 Diagram.Overlap

set_option maxRecDepth 30000

theorem assemble
    (recovered : LocalMatch 6 localData (kernelPlan 7 stock))
    (steps : ∀ j ≤ 7, Compact.Represents chart (panels stock result j) (Wide7.coefficients j))
    (funded : Blend.Billed Discount.units Wide7.coefficients 7 250205075298)
    (rest : sumPlan Discount.units (reject 7 mask (Gates.Deep.schedule Slices.Paired.watchPoints 7 6 localData stock)) ≤ Slices.Paired.cap)
    {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 241/48 ≤ g)
    (ha : Charted n lo hi)
    (hp : Packets.Verified measure pos' lo hi 5 tailCap coupon)
    (hq : Packets.Verified measure neg' hi lo 5 tailCap coupon)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-939/200) := by
  have hd : Domain Discount.units z₀ (1/(48*(241/48))) := by
    refine ⟨zpos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,Discount.units,Units.share]
    all_goals norm_num [Discount.units,Units.limit]
  refine Diagram.Overlap.gap_paired (f:=250205075298) (r':=Slices.Paired.cap) (rows:=Wide7.coefficients) (m:=7) (k:=6) (mask:=mask)
    (c:=chart) (s:=Discount.units) (v':=nearPairs) (L:=added) (F:=localData)
    (sc:=measure)
    (b:=coupon) (e:=tailCap) (h:=5)
    (by unfold limited chart; decide) hc hn (by norm_num [G]) hd
    start_ok added_ok (by norm_num [Discount.units,p,Units.limit]) ?_ degree_ok ?_ ⟨Discount.single_bound,Discount.joint_bound⟩ ?_ ?_ recovered steps funded Slices.Paired.allowed rest
    (start_barrier (U:=U) (k:=8640) (by decide) (by norm_num [G])
      (by constructor <;> norm_num [M])) ?_ ?_ ?_ (fun _ h => h) (by norm_num [measure,Units.limit]) ha hp hq covers_all hg hψ
  · refine ⟨row0,added.tail,rfl,⟨rfl,rfl,?_⟩,?_⟩
    · intro z
      rw [show table row0.x = unfolded by decide +kernel]
      exact wide_eq hn z
    rw [Discount.first,stake,val]
    norm_num [cash,unit,p,Q]
  · norm_num [Discount.units,Units.limit,rate,nearPairs,Wide6.nearPairs,Weighted.Wide5.nearPairs,U]
  · change cash (sumPlan Discount.units (xs [row0])) + cash 35533492807 ≤ a
    rw [Discount.first]
    norm_num [cash,unit,a]
  · norm_num [cash,unit,b]
  all_goals norm_num [G,innerR,contactV,cash,unit,Slices.Paired.cap,R,V,M,U,rate,startRate,nearPairs,Wide6.nearPairs,Weighted.Wide5.nearPairs]

end Paired

end Bilayer.Triplet.Cluster.Stamp
