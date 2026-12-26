module

public import Bilayer.Signal.Expanded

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

open Signal Lin
/-! # The fourth spatial power of the third frequency moment -/

set_option maxRecDepth 80000
set_option maxHeartbeats 160000000

def r340 : Lin :=
  [(3,1,-2016), (3,3,-288), (25,1,288), (25,2,288),
      (27,0,-8736), (27,2,-2016), (33,0,192), (81,0,160),
      (604,1,-640), (1378,1,144), (1710,1,-128), (42068,1,-1344),
      (42078,2,-144), (42086,1,-1152), (42134,1,-480), (51204,1,-352),
      (51846,1,-144), (53796,1,-768), (54454,1,-288), (57818,1,288),
      (57826,1,144), (57826,2,144), (57834,1,768), (57882,1,352),
      (59188,0,-1856), (59202,0,480), (60586,0,896), (60634,0,208),
      (65526,1,-144), (65542,1,-384), (69958,0,-896), (72996,0,480),
      (73748,0,-864), (79222,0,-640), (87382,0,-384), (136270,0,-1536),
      (144742,0,-1248), (675150,0,-128), (5152078,0,-336)]

def r341 : Lin :=
  [(3,1,-864), (3,3,-288), (25,1,-288), (25,2,288),
      (27,2,-2016), (604,1,-432), (606,1,-208), (1378,1,144),
      (1710,1,-128), (42068,1,-864), (42070,1,-480), (42078,1,-288),
      (42078,2,-144), (42086,1,-672), (42134,1,-272), (51204,1,-144),
      (51846,1,-352), (53796,1,-288), (54454,1,-768), (57818,1,288),
      (57826,1,144), (57826,2,144), (57834,1,288), (57882,1,144),
      (65526,1,-432), (65542,1,-384)]

theorem table340 : Lin.row 3 4 false = r340 := by
  rw [fast_eq]
  exact eq_of_beq (by decide +kernel)

theorem table341 : Lin.row 3 4 true = r341 := by
  rw [fast_eq]
  exact eq_of_beq (by decide +kernel)

def read : ℕ → ℕ → Bool → Lin
  | 3,4,false => r340
  | 3,4,true => r341
  | k,m,b => Height.read k m b

theorem read_eq (k m : ℕ) (b : Bool) : read k m b = lookup k m b := by
  unfold read
  split
  · rw [Signal.lookup_eq,table340]
  · rw [Signal.lookup_eq,table341]
  · exact Height.read_eq _ _ _

def write (k : ℕ) : ℕ → Band → Lin
  | _, [] => []
  | m, h::p => Lin.mul h.1 (read k m false) ++ Lin.mul h.2 (read k m true) ++
      write k (m+1) p

theorem write_eq (k m : ℕ) (B : Band) : write k m B = applyBand k m B := by
  induction B generalizing m with
  | nil => rfl
  | cons h p ih => rw [write,read_eq,read_eq,ih,applyBand]

def expanded (q : Weights) : Lin :=
  Lin.compact (Lin.diff (write 0 0 q.w ++ write 2 0 q.v) (write 3 0 q.b))

theorem expanded_eq (q : Weights) : moments q = expanded q := by
  simp only [Signal.moments,expanded,write_eq]


end Bilayer.Station
