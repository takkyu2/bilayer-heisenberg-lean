module

public import Bilayer.Stamp.Actual
public import Bilayer.Stamp.Price
public import Bilayer.Slices.Wide6Base

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


open Slices.Wide6

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Long

def measure : Weighted.Units := ⟨68,100,1,244⟩
def coupon : Rates := ⟨393603197495,60022724294,27852375309⟩

def lo : List ℕ := [2017,2082,2080]
def hi : List ℕ := [2209,2146,2144]

def pos := forward nearPairs 6 5 localData stock
def neg := backward nearPairs 6 5 localData stock

end Long

end Bilayer.Triplet.Cluster.Stamp
