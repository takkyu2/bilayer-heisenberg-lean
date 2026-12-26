module

public import Bilayer.Seventh.LongUnit
public import Bilayer.Seventh.Tables.Wide7Unit

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp.Long
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker Slices.Wide7

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def pos' := forward nearPairs 7 6 localData stock
def neg' := backward nearPairs 7 6 localData stock

end Bilayer.Triplet.Cluster.Stamp.Long
