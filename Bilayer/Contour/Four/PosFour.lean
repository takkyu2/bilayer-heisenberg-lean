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

theorem pos4 : Packets.checkTerms (reduced measure) 4 lo hi
    (Loops.groups (Loops.sortedRows (gathered (prefixRows measure pos 4)))) coupon = true := by decide +kernel

end ShortBox

end Bilayer.Triplet.Cluster.Stamp
