module

public import Bilayer.Contour.Column.Price
public import Bilayer.Seventh.LongUnit

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp.LevelFive
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker

def measure : Weighted.Units := ⟨68,100,1,240⟩
def coupon : Rates := ⟨384317627068,58094634634,28368750001⟩
def tailCap : ℕ := 35826262043

def qualifies (V : Plan) (L K : List ℕ) (j : ℕ) :=
  Packets.checkTerms (reduced measure) j L K
    (Loops.groups (Loops.sortedRows (gathered (prefixRows measure V j)))) coupon

end Bilayer.Triplet.Cluster.Stamp.LevelFive
