module

public import Bilayer.Six.Pool

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Dynamic.Six
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open Fourth

variable {P : Period} {n : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {a b c d e f : Addr}
set_option maxHeartbeats 600000

/-! The extreme axial displacement. The layer coordinate stores
the *relative sublattice*, hence the boolean true at (5,0) in one layer. -/

def endpoint : Addr := ((5,0),true)

def outerRow : Lin :=
  [(227912425653,0,36),(240715313653,0,-18),(13272056915279,0,18)]

set_option maxRecDepth 240000 in
set_option maxHeartbeats 0 in
theorem outer_checked :
    summarized (leftArms endpoint) (rightArms endpoint) = outerRow := by
  exact eq_of_beq (by decide +kernel)

theorem outer_val (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u) :
    val u outerRow = 6912 * around u 5 endpoint := by
  rw [← outer_checked]
  exact summarized_five hn hg hu (by norm_num [Close,endpoint,Pauli.Patch.Inside])

end Bilayer.Dynamic.Six
