module

public import Bilayer.Paths.Destinations

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner


/-! # Decoded table in the unfolded chart -/

def unfolded : Batch := [
  (576,[(0,(1,-1))]),
  (576,[((-1,-1),0)]),
  (576,[((-1,1),0)]),
  (288,[(0,(0,2))]),
  (288,[((-2,0),0)]),
  (576,[(0,(1,1))]),
  (288,[(0,(2,0))]),
  (288,[((0,-2),0)])]

theorem wide_eq {n : ℕ} (hn : 0 < n) (z : ℝ) :
    Diagram.read n z unfolded = (288:ℂ) • spokes z (0 : Rung n) := by
  rw [spokes,corners hn (cord z 0) (cord_self _ _)]
  simp only [unfolded,read_cons,read_nil,localNet,weave_cons,weave_nil,map_zero,mul_one,
    spread,add_zero]
  simp only [show ∀ i : Rung n, cord z i 0 = cord z 0 i from fun i => cord_swap i _ z]
  push_cast
  module

end Bilayer.Triplet.Cluster.Paths
