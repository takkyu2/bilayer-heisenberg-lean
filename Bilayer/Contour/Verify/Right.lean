module

public import Bilayer.Contour.Verify.Constants

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Counted Paths


namespace Contour


set_option maxHeartbeats 63000000 in
set_option maxRecDepth 10000 in
theorem high_edge {u w : ℝ} (hu : u ∈ Set.Icc 0 U)
    (hw : w ∈ Set.Icc (fraction*R) R) {d : ℕ} (hd : d ≤ 4) :
    Marker.debit Q u p (a+(R-w)) (b+w) gain d ≤ tag u d ∧
    (d ≤ 1 → smallPrice z₀ u (a+(R-w)) (b+w) d ≤ sharp+4*credit u) := by
  obtain ⟨x,hx,rfl⟩ := Point.coordinates hu (by norm_num [U] : U < 2204566/10000000)
  have hh : w - fraction*R ∈ Set.Icc 0 (R - fraction*R) :=
    ⟨sub_nonneg.mpr hw.1,sub_le_sub_right hw.2 _⟩
  obtain ⟨y,hy,he⟩ := Point.coordinates hh
    (by norm_num [R,fraction] : R - fraction*R < 448705/10000000)
  rw [sub_eq_iff_eq_add.mp he]
  constructor
  · interval_cases d
    all_goals
      simp only [tag,largeP,otherP,sharp,fraction,Marker.debit,gain,Adjacent.debit,Adjacent.lower,Paths.debit,Corner.debit,Spin.debit,
      cut2,Corner.cut,loadPair,credit,rootTerm,penalty,lambda,Spin.bound,limit,Spin.factor,
      traceBound,Q,R,a,b,p,Marker.shared,G]
      norm_num
      rw [← sub_nonneg]
      ring_nf
      field_simp
      ring_nf
      positivity
  intro hd'
  interval_cases d
  all_goals
    simp only [fraction,smallPrice,freePrice,free,singleMax,fullMax,balanceMax,pairRate,dropPair,
      loadPair,mixCost,room,stake,val,Q,sharp,a,b,R,credit]
    push_cast
    rw [← sub_nonneg]
    ring_nf
    field_simp
    ring_nf
    positivity

end Contour

end Bilayer.Triplet.Cluster.Stamp
