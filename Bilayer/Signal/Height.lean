module

public import Bilayer.Signal.Filter

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Signal
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


open Lin
namespace Height

set_option maxRecDepth 35000
set_option maxHeartbeats 45000000

def r330 : Lin :=
  [(3,1,-504), (25,1,72), (25,2,-72), (27,0,-2448),
      (27,2,-216), (604,1,-180), (1378,1,36), (1710,1,-72),
      (42068,1,-360), (42078,2,-108), (42086,1,-360), (42134,1,-180),
      (51204,1,-108), (51846,1,-36), (53796,1,-216), (54454,1,-72),
      (57818,1,72), (57826,1,36), (57826,2,36), (57834,1,216),
      (57882,1,108), (59188,0,-576), (59202,0,144), (60586,0,288),
      (60634,0,72), (65526,1,-36), (65526,2,-72), (65542,1,-144),
      (69958,0,-288), (72996,0,144), (73748,0,-240), (79222,0,-192),
      (87382,0,-96), (136270,0,-480), (144742,0,-432), (675150,0,-40),
      (5152078,0,-112)]

theorem table330 : row 3 3 false = r330 := by
  rw [fast_eq]
  exact eq_of_beq (by decide +kernel)

def r331 : Lin :=
  [(3,1,-216), (25,1,-72), (25,2,-72), (27,2,-216),
      (604,1,-108), (606,1,-72), (1378,1,36), (1710,1,-72),
      (42068,1,-216), (42070,1,-144), (42078,1,-72), (42078,2,-108),
      (42086,1,-216), (42134,1,-108), (51204,1,-36), (51846,1,-108),
      (53796,1,-72), (54454,1,-216), (57818,1,72), (57826,1,36),
      (57826,2,36), (57834,1,72), (57882,1,36), (65526,1,-108),
      (65526,2,-72), (65542,1,-144)]

theorem table331 : row 3 3 true = r331 := by
  rw [fast_eq]
  exact eq_of_beq (by decide +kernel)

end Height
end Bilayer.Signal
