module

public import Bilayer.Paths.Wide

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner


/-! # Period four identifies the two endpoints along each axis -/

def folded : Batch := [
  (576,[(0,(3,3))]),
  (576,[(0,(1,3))]),
  (576,[(0,(3,1))]),
  (576,[(0,(0,2))]),
  (576,[(0,(1,1))]),
  (576,[(0,(2,0))])]

theorem folded_eq {n : ℕ} (hn : 0 < n) (hc : Chart.Fits ⟨4,true⟩ n) (z : ℝ) :
    Diagram.read n z folded = (288:ℂ) • spokes z (0 : Rung n) := by
  rw [spokes,corners hn (cord z 0) (cord_self _ _)]
  simp only [folded,read_cons,read_nil,localNet,weave_cons,weave_nil,map_zero,mul_one,
    spread,add_zero]
  have e {a b : Cell} (h : Chart.reduce ⟨4,true⟩ a = b) : wrap n a = wrap n b := by
    rw [← h,wrap_reduce hc]
  rw [show wrap n (-2,0) = wrap n (2,0) from e (by decide),
    show wrap n (0,-2) = wrap n (0,2) from e (by decide),
    show wrap n (-1,-1) = wrap n (3,3) from e (by decide),
    show wrap n (-1,1) = wrap n (3,1) from e (by decide),
    show wrap n (1,-1) = wrap n (1,3) from e (by decide)]
  push_cast
  module

end Bilayer.Triplet.Cluster.Paths
