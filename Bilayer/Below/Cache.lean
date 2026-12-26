module

public import Bilayer.Below.ShortRows

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices
open Function Translation Compact Weighted Later9

namespace Origins
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false


def prepared (p : Plan) (v : Rows) :=
  [Compact.scale 24 (Compact.scale (-1) (Compact.tensor (Compact.scale (-1) (slot p 1).rows) v))]

theorem reuse (p : Plan) :
    [line (negate (timesItem (negate (slot p 1)) (slot initialRows 7)))] =
    prepared p short6 := congrArg (prepared p) short6_eq

theorem saved31 : seg8ABABB = prepared lx short6 := seg31.trans (reuse lx)
theorem saved46 : seg8BABBB = prepared ly short6 := reuse ly
theorem saved61 : seg8BBBBABBBA = prepared lz short6 := reuse lz


end Origins

end Bilayer.Triplet.Cluster.Diagram.Slices
