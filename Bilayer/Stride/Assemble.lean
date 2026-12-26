module

public import Bilayer.Stride.Criterion
public import Bilayer.Below.Verify.Ticket
public import Bilayer.Below.Price
public import Bilayer.Below.Expense.Grid9
public import Bilayer.Below.Expense.Align
public import Bilayer.Below.Expense.Carry
public import Bilayer.Seventh.Points
public import Bilayer.Seventh.Expense.Low
public import Bilayer.Stamp.WindBind

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Paths Diagram.Slices


namespace Below
open Long (lo hi pos' neg')
open Diagram.Slices.Wide7 Diagram.Overlap

set_option maxRecDepth 30000

theorem assemble_stride
    (recovered : LocalMatch 6 localData (kernelPlan 7 stock))
    (steps : ∀ j ≤ 9, Compact.Represents chart (panels stock Later9.result j) (Slices.Below.coefficients9 j))
    (funded : Blend.Billed BelowPrice.units Slices.Below.coefficients9 9 278853380536)
    (rest : sumPlan BelowPrice.units (reject 9 Later9.mask (Gates.Deep.schedule Slices.Below.watchPoints 7 6 localData stock)) ≤ Slices.Below.cap9)
    {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 49752/10000 ≤ g)
    (ha : Charted n lo hi)
    (hp : Packets.Verified measure pos' lo hi 5 tailCap coupon)
    (hq : Packets.Verified measure neg' hi lo 5 tailCap coupon)
    (hX : Contact.Approval measure Slices.Below.watchPoints nearPairs 7 6 localData stock false lo 5 Contact.Large.cap)
    (hY : Contact.Approval measure Slices.Below.watchPoints nearPairs 7 6 localData stock true hi 5 Contact.Large.cap)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-939/200) := by
  have hd : Domain BelowPrice.units z₀ (1/(48*(239/48))) := by
    refine ⟨zpos,?_,?_,?_,?_,?_,?_⟩
    · rw [val]
      norm_num [Q,BelowPrice.units,Units.share]
    all_goals norm_num [BelowPrice.units,Units.limit]
  refine Diagram.Overlap.gap_stride (f:=278853380536) (r':=Slices.Below.cap9) (rows:=Slices.Below.coefficients9) (m:=7) (k:=6) (r:=9) (mask:=Later9.mask)
    (c:=chart) (s:=BelowPrice.units) (v':=nearPairs) (L:=added) (F:=localData)
    (sc:=measure)
    (b:=coupon) (e:=tailCap) (h:=5)
    (by unfold limited chart; decide) hc hn (by norm_num [G]) hd
    start_ok added_ok (by norm_num [BelowPrice.units,p,Units.limit]) ?_ Slices.Below.degree9 ?_ ⟨BelowPrice.single_bound,BelowPrice.joint_bound⟩ ?_ ?_ recovered steps funded Slices.Below.allowed rest
    (start_barrier (U:=U) (k:=8640) (by decide) (by norm_num [G])
      (by constructor <;> norm_num [M])) ?_ ?_ ?_ ?_ (fun _ h => h) (by norm_num [measure,Units.limit]) ha hp hq hX hY covers_all hg hψ
  · refine ⟨row0,added.tail,rfl,⟨rfl,rfl,?_⟩,?_⟩
    · intro z
      rw [show table row0.x = unfolded by decide +kernel]
      exact wide_eq hn z
    rw [BelowPrice.first,stake,val]
    norm_num [cash,unit,p,Q]
  · norm_num [BelowPrice.units,Units.limit,rate,nearPairs,Wide6.nearPairs,Weighted.Wide5.nearPairs,U]
  · change cash (sumPlan BelowPrice.units (xs [row0])) + cash 36693382126 ≤ a
    rw [BelowPrice.first]
    norm_num [cash,unit,a]
  · norm_num [cash,unit,b]
  all_goals norm_num [G,innerR,sparseV,regularV,cash,unit,Slices.Below.cap9,R,V,M,U,rate,startRate,nearPairs,Wide6.nearPairs,Weighted.Wide5.nearPairs]

end Below

end Bilayer.Triplet.Cluster.Stamp
