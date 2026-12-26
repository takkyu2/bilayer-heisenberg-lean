module

public import Bilayer.Seventh.BoxFour.Unit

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

namespace FourBox

theorem neg4 : checkTerms (reduced measure) 4 hi lo
    (mergeTerms (gathered (prefixRows measure neg 4))) coupon = true := by decide +kernel

end FourBox

end Bilayer.Triplet.Cluster.Stamp
