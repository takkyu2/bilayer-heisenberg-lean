module

public import Bilayer.Fourth.Cross

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic.Fourth
open Translation Response Bilayer.Order

open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}

open scoped BigOperators
open Dynamic.Lin
variable {u : Wave (box n g)}
variable {a b c d e f x : Addr}


/-! # A fourth-moment row in the same units as the lower moments -/

def processed (A B : List Arm) :=
  A.flatMap fun r => compact (B.flatMap (pair r))

theorem val_processed (A B : List Arm) :
    val u (processed A B) = val u (cross A B) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    simp only [processed,cross,List.flatMap_cons,val_append,val_compact]
    rw [show val u (A.flatMap fun r => compact (B.flatMap (pair r))) =
      val u (cross A B) from ih]
    rfl

def fourthRow : Lin :=
  [(0,0,300), (0,2,168), (0,4,12), (3,1,16),
      (3,2,-48), (3,4,-4), (25,1,336), (25,2,16),
      (25,3,48), (27,0,-112), (27,2,-48), (27,3,16),
      (33,0,304), (33,2,96), (81,0,144), (81,2,48),
      (604,1,-24), (604,2,8), (606,2,20), (1378,1,16),
      (1378,2,-4), (1710,1,40), (42068,1,-48), (42068,2,16),
      (42070,2,40), (42078,2,8), (42078,3,-8), (42086,1,-64),
      (42086,2,-32), (42134,1,-24), (42134,2,-16), (42650,1,64),
      (43254,1,-16), (44438,1,-32), (44486,1,-8), (51204,1,8),
      (51204,2,-16), (51218,1,32), (51846,1,-16), (51846,2,-8),
      (53796,1,16), (53796,2,-32), (54454,1,-32), (54454,2,-16),
      (54486,1,-16), (57818,1,32), (57818,2,-8), (57826,1,8),
      (57826,2,-8), (57826,3,8), (57834,1,16), (57834,2,32),
      (57882,2,16), (59188,0,-32), (59202,0,24), (60586,0,32),
      (60634,0,4), (65526,1,-8), (65526,2,8), (65542,1,80),
      (69958,0,-16), (72996,0,8), (73748,0,-48), (74516,1,16),
      (79222,0,80), (87382,0,40), (132134,2,-8), (132190,1,-32),
      (136270,0,-80), (136318,0,-16), (136334,0,-16), (163674,0,8),
      (168234,2,8), (168290,1,32), (172898,1,32), (182426,1,16),
      (675150,0,20), (5126486,2,-4), (5126494,1,-16), (5126574,1,-8),
      (5139310,0,-8), (5152078,0,-16), (5152142,0,-16), (5152222,0,-4),
      (5177854,0,-8), (5210026,0,16), (5658330,2,4), (5658338,1,16),
      (5658418,1,8), (5685218,1,8), (6904410,0,8), (8225602,0,16),
      (8241834,0,16), (8241882,0,16), (8274394,0,8), (104545882,0,4)]

set_option maxRecDepth 160000 in
set_option maxHeartbeats 160000000 in
theorem table400 : compact (processed tree tree) = mul 18 fourthRow := by
  exact eq_of_beq (by decide +kernel)

theorem row_four (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u) :
    val u fourthRow = 96 * 𝔼 p, spectrum u p 4 := by
  have h := congrArg (val u) table400
  rw [val_compact,val_processed,around_four hn hg hu,val_mul] at h
  have m := measured u 4 0 false
  simp only [symbol,pow_zero,Bool.false_eq_true,ite_false,mul_one,one_mul,
    filtered,radial] at m
  rw [m]
  push_cast at h
  linarith only [h]


end Bilayer.Dynamic.Fourth
