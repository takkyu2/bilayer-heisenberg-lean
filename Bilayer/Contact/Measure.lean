module

public import Bilayer.Contact.Constants

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Counted Paths


namespace Wind


set_option maxHeartbeats 125000000 in
set_option maxRecDepth 10000 in
theorem measured {u r s : ℝ} (hu : u ∈ Set.Icc 0 U) (hr : r ∈ Set.Icc 0 R)
    (hs : s ∈ Set.Icc 0 fraction) {d : ℕ} (hd : d ≤ 4) :
    mixed u r (s*r) d ≤ 6*(contactV+M*(U-u)+contactL*(d-4*s)) := by
  obtain ⟨x,hx,rfl⟩ := Point.coordinates hu (by norm_num [U] : U < 2159929/10000000)
  obtain ⟨y,hy,rfl⟩ := Point.coordinates hr (by norm_num [R] : R < 685001/10000000)
  obtain ⟨z,hz,rfl⟩ := Point.coordinates hs (by norm_num [fraction] : fraction < 218751/1000000)
  interval_cases d
  all_goals
    simp only [mixed,contactV,M,contactL,Marker.debit,gain,Adjacent.debit,Adjacent.lower,Paths.debit,Corner.debit,Spin.debit,
      cut2,Corner.cut,loadPair,credit,rootTerm,penalty,lambda,Spin.bound,limit,Spin.factor,
      U,traceBound,Q,R,a,b,p,Counted.charge,G,max_def]
    norm_num
    rw [← sub_nonneg]
    ring_nf
    field_simp
    ring_nf
    positivity

end Wind

end Bilayer.Triplet.Cluster.Stamp
