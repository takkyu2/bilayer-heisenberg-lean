module

public import Bilayer.Contour.Column.Price
public import Bilayer.Seventh.LongUnit

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp.Below
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker

def measure : Weighted.Units := ⟨68,100,1,239⟩
def coupon : Rates := ⟨387377308123,58493547171,28500845926⟩
def tailCap : ℕ := 36870589272

def qualifies (V : Plan) (L K : List ℕ) (j : ℕ) :=
  Packets.checkTerms (reduced measure) j L K
    (Loops.groups (Loops.sortedRows (gathered (prefixRows measure V j)))) coupon

end Bilayer.Triplet.Cluster.Stamp.Below
