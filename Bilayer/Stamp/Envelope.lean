module

public import Bilayer.Stamp.FaceUnit
public import Bilayer.Stamp.WindUnit

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


/- The original estimates used a cancellation in the trace of the degree-six
double component. Pay the excess for evaluating that trace row by row. -/
def Wind.tailCap : ℕ := 27325702251
def Face.tailCap : ℕ := 46612060630

theorem Wind.tail_eq : Wind.tailCap = Wind.remainder + 85000000 := by decide
theorem Face.tail_eq : Face.tailCap = Face.remainder + 18000000 := by decide
end Bilayer.Triplet.Cluster.Stamp
