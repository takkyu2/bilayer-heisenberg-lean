module

public import Bilayer.LevelFive.Verify.Criterion
public import Bilayer.LevelFive.Verify.Ticket
public import Bilayer.LevelFive.Price
public import Bilayer.LevelFive.Expense.Base
public import Bilayer.Seventh.Points
public import Bilayer.Seventh.Expense.Low
public import Bilayer.Stamp.WindBind

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Paths Diagram.Slices


namespace LevelFive
open Long (lo hi pos' neg')
open Diagram.Slices.Wide7 Diagram.Overlap

set_option maxRecDepth 30000

theorem assemble
    (recovered : LocalMatch 6 localData (kernelPlan 7 stock))
    (steps : ∀ j ≤ 7, Compact.Represents chart (panels stock result j) (Wide7.coefficients j))
    (funded : Blend.Billed FivePrice.units Wide7.coefficients 7 256574243471)
    (rest : sumPlan FivePrice.units (reject 7 mask (Gates.Deep.schedule Slices.LevelFive.watchPoints 7 6 localData stock)) ≤ Slices.LevelFive.cap)
    {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 5 ≤ g)
    (ha : Charted n lo hi)
    (hp : Packets.Verified measure pos' lo hi 5 tailCap coupon)
    (hq : Packets.Verified measure neg' hi lo 5 tailCap coupon)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-939/200) := by
  have hd : Domain FivePrice.units z₀ (1/(48*(5))) := by
    refine ⟨zpos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,FivePrice.units,Units.share]
    all_goals norm_num [FivePrice.units,Units.limit]
  refine Diagram.Overlap.gap_five (f:=256574243471) (r':=Slices.LevelFive.cap) (rows:=Wide7.coefficients) (m:=7) (k:=6) (mask:=mask)
    (c:=chart) (s:=FivePrice.units) (v':=nearPairs) (L:=added) (F:=localData)
    (sc:=measure)
    (b:=coupon) (e:=tailCap) (h:=5)
    (by unfold limited chart; decide) hc hn (by norm_num [G]) hd
    start_ok added_ok (by norm_num [FivePrice.units,p,Units.limit]) ?_ degree_ok ?_ ⟨FivePrice.single_bound,FivePrice.joint_bound⟩ ?_ ?_ recovered steps funded Slices.LevelFive.allowed rest
    (start_barrier (U:=U) (k:=8640) (by decide) (by norm_num [G])
      (by constructor <;> norm_num [M])) ?_ ?_ ?_ (fun _ h => h) (by norm_num [measure,Units.limit]) ha hp hq covers_all hg hψ
  · refine ⟨row0,added.tail,rfl,⟨rfl,rfl,?_⟩,?_⟩
    · intro z
      rw [show table row0.x = unfolded by decide +kernel]
      exact wide_eq hn z
    rw [FivePrice.first,stake,val]
    norm_num [cash,unit,p,Q]
  · norm_num [FivePrice.units,Units.limit,rate,nearPairs,Wide6.nearPairs,Weighted.Wide5.nearPairs,U]
  · change cash (sumPlan FivePrice.units (xs [row0])) + cash 36107191996 ≤ a
    rw [FivePrice.first]
    norm_num [cash,unit,a]
  · norm_num [cash,unit,b]
  all_goals norm_num [G,innerR,contactV,cash,unit,Slices.LevelFive.cap,R,V,M,U,rate,startRate,nearPairs,Wide6.nearPairs,Weighted.Wide5.nearPairs]

end LevelFive

end Bilayer.Triplet.Cluster.Stamp
