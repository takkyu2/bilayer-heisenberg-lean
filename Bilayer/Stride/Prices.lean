module

public import Bilayer.Below.Verify.Costs
public import Bilayer.Stride.Ranges
public import Bilayer.Stride.Propagate

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Counted Paths


namespace Below
open Interior


/-- The supporting line in the degree variable may depend on the
observed two-site mass. Its contribution to the total still vanishes. -/
def ticket (w : ℝ) := 3377/100000 - 36/10000*(w/R)
def regularV : ℝ := 457268/100000
def sparseV : ℝ := 45062/10000
def sparseL : ℝ := 742414/1000000
def targetG : ℝ := 49752/10000
def pairP : ℝ := 4894/1000

def face (u w : ℝ) (d : ℕ) : Prop :=
  major u w d - 6*Stride.rebateOne p d ≤
    6*(regularV + M*(U-u) + ticket w*(d-4*w/R))

end Below

end Bilayer.Triplet.Cluster.Stamp
