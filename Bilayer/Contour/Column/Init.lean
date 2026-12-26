module

public import Bilayer.Contour.Column.Price
public import Bilayer.Seventh.LongUnit

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp.Contour
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker

def measure : Weighted.Units := ⟨68,100,1,242⟩
def coupon : Rates := ⟨378332992999,57313092124,28110000000⟩
def tailCap : ℕ := 33840116350

def qualifies (V : Plan) (L K : List ℕ) (j : ℕ) :=
  Packets.checkTerms (reduced measure) j L K
    (Loops.groups (Loops.sortedRows (gathered (prefixRows measure V j)))) coupon

end Bilayer.Triplet.Cluster.Stamp.Contour
