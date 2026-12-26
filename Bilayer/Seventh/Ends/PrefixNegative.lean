module

public import Bilayer.Seventh.Preserve.Extend

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker

variable {s : Weighted.Units} {X Y Z H : Plan}

namespace Long

theorem neg_prefix (j : ℕ) (hj : j ≤ 5) :
    layerRows j neg' = layerRows j neg :=
  Diagram.Preserve.neg_same.rows hj

end Long

end Bilayer.Triplet.Cluster.Stamp
