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


set_option maxHeartbeats 125000000 in
set_option maxRecDepth 16000 in
theorem measured_plus {u r s : ℝ} (hu : u ∈ Set.Icc 0 U) (hr : r ∈ Set.Icc 0 R)
    (hs : s ∈ Set.Icc 0 fraction) {d : ℕ} (hd : d ≤ 4) :
    mixed u r (s*r) d - 6*Stride.rebateOne p d ≤ 6*(sparseV+M*(U-u)+sparseL*(d-4*s)) := by
  obtain ⟨x,hx,rfl⟩ := Point.coordinates hu (by norm_num [U] : U < 2235362/10000000)
  obtain ⟨y,hy,rfl⟩ := Point.coordinates hr (by norm_num [R] : R < 587001/10000000)
  obtain ⟨z,hz,rfl⟩ := Point.coordinates hs (by norm_num [fraction] : fraction < 226501/1000000)
  interval_cases d
  all_goals
    simp only [mixed,Stride.rebateOne,sparseV,M,sparseL,Side.budget,Side.debit,Side.estimate,Side.discount,Side.rootLower,
      Side.cutMove,Marker.Exchange.reward,Marker.Exchange.excess,Marker.Exchange.reduction,
      Marker.Exchange.shift,Marker.Exchange.value,Marker.Exchange.ratio,Adjacent.freeGain,Adjacent.saving,
      singleMax,stake,room,val,Marker.debit,gain,Adjacent.debit,Adjacent.lower,Paths.debit,Corner.debit,Spin.debit,
      cut2,Corner.cut,loadPair,credit,rootTerm,penalty,lambda,Spin.bound,limit,Spin.factor,
      U,traceBound,Q,a,b,p]
    norm_num
    rw [← sub_nonneg]
    ring_nf
    field_simp
    ring_nf
    positivity

end Below

end Bilayer.Triplet.Cluster.Stamp
