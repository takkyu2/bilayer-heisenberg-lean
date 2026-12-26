module

public import Bilayer.Contour.Four.Unit

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


open Slices.Small6

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace ShortBox

theorem neg6 : sumPlan measure (later 5 neg) ≤ tailCap := by decide +kernel

end ShortBox

end Bilayer.Triplet.Cluster.Stamp
