module

public import Bilayer.Contour.Verify.Costs

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Stamp.Contour
open Spin Corner Counted Paths

/-- Freezing the coupling at G in the degree-four condition on the entire
test rectangle would fail at the lower-left corner. This is a failure of
that sufficient inequality, independent of the physical issue of a gap. -/
theorem frozen_fails :
    Marker.shared G sharp 4 <
      Marker.debit Q 0 p (a+(slope 0-0)) (b+0) gain 4 := by
  norm_num [Marker.shared, G, sharp, slope, fraction, R, axis, innerR,
    Marker.debit, gain, Adjacent.debit, Adjacent.lower, Paths.debit, Corner.debit,
    Spin.debit, cut2, Corner.cut, loadPair, credit, rootTerm, penalty, lambda,
    Spin.bound, limit, Spin.factor, traceBound, Q, a, b, p]

end Bilayer.Triplet.Cluster.Stamp.Contour
