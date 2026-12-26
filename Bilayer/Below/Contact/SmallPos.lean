module

public import Bilayer.Below.Contact.Both
public import Bilayer.Below.Four.Unit

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp.Contact
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker

open Slices.Small6
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem pos6 :
    Test InnerFour.measure nearPairs 6 5 localData stock false InnerFour.lo 5 23020561911 := by
  unfold Test Check
  decide +kernel

end Bilayer.Triplet.Cluster.Stamp.Contact
