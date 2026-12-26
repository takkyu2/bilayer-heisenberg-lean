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

theorem neg0 : gathered (layerRows 0 neg) = [] := by decide +kernel

theorem neg1 : Packets.checkTerms (reduced measure) 1 hi lo
    (Loops.groups (Loops.sortedRows (gathered (prefixRows measure neg 1)))) coupon = true := by decide +kernel

theorem neg2 : Packets.checkTerms (reduced measure) 2 hi lo
    (Loops.groups (Loops.sortedRows (gathered (prefixRows measure neg 2)))) coupon = true := by decide +kernel

theorem neg3 : Packets.checkTerms (reduced measure) 3 hi lo
    (Loops.groups (Loops.sortedRows (gathered (prefixRows measure neg 3)))) coupon = true := by decide +kernel

end ShortBox

end Bilayer.Triplet.Cluster.Stamp
