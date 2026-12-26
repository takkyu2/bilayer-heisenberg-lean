module

public import Bilayer.Stamp.Actual
public import Bilayer.Contour.Column.Price
public import Bilayer.Slices.Small6Base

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

namespace Pocket

def measure : Weighted.Units := ⟨70,100,1,240⟩
def coupon : Rates := ⟨393848849813,64755865015,29531250001⟩

def tailCap : ℕ := 27107542461

def lo : List ℕ := [2273,2082,2084]
def hi : List ℕ := [2209,2146,2148]

def pos := forward nearPairs 6 5 localData stock
def neg := backward nearPairs 6 5 localData stock

end Pocket

end Bilayer.Triplet.Cluster.Stamp
