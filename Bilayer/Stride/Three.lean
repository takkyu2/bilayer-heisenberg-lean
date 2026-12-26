module

public import Bilayer.Stride.Prices

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Counted Paths


namespace Below
open Interior


set_option linter.unusedSimpArgs false

def columnRate (u : ℝ) (d : ℕ) : ℝ :=
  if d = 1 then pairP else if d ≤ 2 then otherP else
    if d = 4 then Marker.shared (G+1/8-u) sharp d else Marker.shared targetG sharp d

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16000 in
theorem low_three {u w : ℝ} (hu : u ∈ Set.Icc 0 U)
    (hw : w ∈ Set.Icc 0 (fraction*R)) :
    Side.debit z₀ u p a b R (axis w) w gain 3 ≤ Marker.shared targetG sharp 3 := by
  obtain ⟨x,hx,rfl⟩ := Point.coordinates hu (by norm_num [U] : U < 2235362/10000000)
  obtain ⟨y,hy,rfl⟩ := Point.coordinates hw
    (by norm_num [R,fraction] : fraction*R < 132956/10000000)
  simp only [targetG,sharp,axis,innerR,fraction,Side.debit,Side.estimate,Side.discount,Side.rootLower,
  Side.cutMove,Marker.Exchange.reward,Marker.Exchange.excess,Marker.Exchange.reduction,
  Marker.Exchange.shift,Marker.Exchange.value,Marker.Exchange.ratio,Adjacent.freeGain,Adjacent.saving,
  singleMax,stake,room,val,max_def,Marker.debit,gain,Adjacent.debit,Adjacent.lower,Paths.debit,Corner.debit,Spin.debit,
  cut2,Corner.cut,loadPair,credit,rootTerm,penalty,lambda,Spin.bound,limit,Spin.factor,
  traceBound,Q,R,a,b,p,Marker.shared,G]
  norm_num
  rw [← sub_nonneg]
  ring_nf
  field_simp
  ring_nf
  positivity

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 16000 in
theorem high_three {u w : ℝ} (hu : u ∈ Set.Icc 0 U)
    (hw : w ∈ Set.Icc (fraction*R) R) :
    Side.debit z₀ u p a b R R w gain 3 ≤ Marker.shared targetG sharp 3 := by
  obtain ⟨x,hx,rfl⟩ := Point.coordinates hu (by norm_num [U] : U < 2235362/10000000)
  have hh : w - fraction*R ∈ Set.Icc 0 (R - fraction*R) :=
    ⟨sub_nonneg.mpr hw.1,sub_le_sub_right hw.2 _⟩
  obtain ⟨y,hy,he⟩ := Point.coordinates hh
    (by norm_num [R,fraction] : R - fraction*R < 454045/10000000)
  rw [sub_eq_iff_eq_add.mp he]
  simp only [targetG,sharp,fraction,Side.debit,Side.estimate,Side.discount,Side.rootLower,
  Side.cutMove,Marker.Exchange.reward,Marker.Exchange.excess,Marker.Exchange.reduction,
  Marker.Exchange.shift,Marker.Exchange.value,Marker.Exchange.ratio,Adjacent.freeGain,Adjacent.saving,
  singleMax,stake,room,val,max_def,Marker.debit,gain,Adjacent.debit,Adjacent.lower,Paths.debit,Corner.debit,Spin.debit,
  cut2,Corner.cut,loadPair,credit,rootTerm,penalty,lambda,Spin.bound,limit,Spin.factor,
  traceBound,Q,R,a,b,p,Marker.shared,G]
  norm_num
  rw [← sub_nonneg]
  ring_nf
  field_simp
  ring_nf
  positivity

theorem price_amount {u w : ℝ} (hu : u ∈ Set.Icc 0 U) (hw : w ∈ Set.Icc 0 R)
    {d : ℕ} (hd : d ≤ 4) :
    Side.debit z₀ u p a b R (slope w) w gain d - Stride.rebateOne p d ≤ columnRate u d := by
  by_cases he : d = 3
  · subst d
    norm_num [columnRate,Stride.rebateOne]
    unfold slope
    split
    · exact low_three hu ⟨hw.1,by assumption⟩
    next h => exact high_three hu ⟨le_of_not_ge h,hw.2⟩
  apply (sub_le_sub (slope_price hu hw hd).1 (le_refl (Stride.rebateOne p d))).trans
  interval_cases d <;> norm_num [columnRate,tag,pairP,largeP,otherP,Stride.rebateOne,p] at *

theorem shared_amount {g u : ℝ} (hg : targetG ≤ g) (hu : G+1/8-u ≤ g)
    {d : ℕ} (hd : d ≤ 4) : columnRate u d ≤ Marker.shared g sharp d := by
  unfold G at *
  interval_cases d <;> norm_num [columnRate,pairP,otherP,Marker.shared,G,sharp,targetG] at * <;>
    linarith

theorem top_three {u : ℝ} {d : ℕ} (hd : d ≤ 2) : columnRate u d ≤ pairP := by
  interval_cases d <;> norm_num [columnRate,pairP,otherP]

theorem other_three {u : ℝ} {d : ℕ} (hd : d ≤ 2) (he : d ≠ 1) :
    columnRate u d ≤ otherP := by simp [columnRate,hd,he]

end Below

end Bilayer.Triplet.Cluster.Stamp
