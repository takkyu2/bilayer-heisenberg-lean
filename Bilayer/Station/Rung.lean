module

public import Bilayer.Station.Symmetry

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Station
open Translation Response Bilayer.Order Bilayer.Dynamic

open Ward hiding wave kernel
open scoped BigOperators
variable {P : Period} {n : ℕ} {g : ℝ}
variable {u : Wave (box n g)} {i j k l : Addr}

/-! # The stationarity row for an in-plane bond and a rung -/

open Lin

def constraint : Lin :=
  [(3,0,-2),(25,0,2),(25,1,-2),(27,1,2),
   (604,0,1),(1378,0,-1),(42068,0,2),(42078,1,-1),
   (42086,0,-2),(42134,0,-1),(51204,0,-1),(51846,0,1),
   (53796,0,-2),(54454,0,2),(57818,0,-2),(57826,0,-1),
   (57826,1,1),(57834,0,2),(57882,0,1),(65526,0,1)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
theorem constraint_eq : equality home vertical home east = constraint :=
  eq_of_beq (by decide +kernel)

theorem constraint_zero (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u) :
    val u constraint = 0 := by
  rw [← constraint_eq]
  exact no_cost hn hg hu (close_home 5) (by simp [Close,Pauli.Patch.Inside,vertical])
    (close_home 5) (by simp [Close,Pauli.Patch.Inside,east]) (by decide) (by decide)

end Bilayer.Station
