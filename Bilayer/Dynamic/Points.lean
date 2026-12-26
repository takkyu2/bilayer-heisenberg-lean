module

public import Bilayer.Dynamic.Radial

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Memoizing the eight displacements at each frequency order -/

namespace Lin

set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

def base (p : ℕ × Addr) :=
  if p.1 = 0 then mul 8 (s p.2 home)
  else if p.1 = 2 then mul 2 (compact (ztwo p.2))
  else compact (zthree p.2)

def p2000 : Lin :=
  [(0,0,48), (0,2,12), (3,2,-4), (25,1,32),
      (27,0,-16), (33,0,32), (81,0,16)]

theorem check2000 : base (2,((0,0),false)) = p2000 := by
  exact eq_of_beq (by decide +kernel)

def p2001 : Lin :=
  [(0,2,-12), (3,2,4), (25,1,-32), (1378,0,-8),
      (51846,0,8), (54454,0,16), (57818,0,-16), (57826,0,-8),
      (65526,0,8)]

theorem check2001 : base (2,((0,0),true)) = p2001 := by
  exact eq_of_beq (by decide +kernel)

def p2100 : Lin :=
  [(25,1,8), (1378,0,4), (42078,2,-2), (42086,1,-8),
      (42134,1,-4), (43254,0,-4), (44438,0,-8), (44486,0,-2),
      (51846,0,-4), (54454,0,-8), (54486,0,-4), (57818,0,8),
      (57826,0,2), (57826,2,2), (57834,1,8), (57882,1,4),
      (65526,0,-2), (74516,0,4), (172898,0,8), (182426,0,4),
      (5685218,0,2)]

theorem check2100 : base (2,((1,0),false)) = p2100 := by
  exact eq_of_beq (by decide +kernel)

def p2101 : Lin :=
  [(0,0,-12), (25,1,-8), (27,0,4), (33,0,-16),
      (81,0,-8), (42078,2,2), (42086,1,8), (42134,1,4),
      (57826,2,-2), (57834,1,-8), (57882,1,-4), (59202,0,-4),
      (60586,0,-8), (60634,0,-2), (72996,0,-4), (73748,0,4),
      (136270,0,8), (144742,0,4), (5152078,0,2)]

theorem check2101 : base (2,((1,0),true)) = p2101 := by
  exact eq_of_beq (by decide +kernel)

def p2110 : Lin :=
  [(33,0,8), (42086,1,-8), (57834,1,8), (59202,0,8),
      (60586,0,8), (72996,0,4), (73748,0,-8), (132134,2,-2),
      (132190,1,-8), (136270,0,-8), (136318,0,-4), (136334,0,-4),
      (144742,0,-4), (168234,2,2), (168290,1,8), (8225602,0,4),
      (8241834,0,4)]

theorem check2110 : base (2,((1,1),false)) = p2110 := by
  exact eq_of_beq (by decide +kernel)

def p2111 : Lin :=
  [(42086,1,8), (43254,0,8), (44438,0,8), (54454,0,4),
      (54486,0,4), (57818,0,-4), (57834,1,-8), (74516,0,-8),
      (132134,2,2), (132190,1,8), (168234,2,-2), (168290,1,-8),
      (172898,0,-8), (172946,0,-4), (172962,0,-4), (182426,0,-4),
      (7519478,0,4), (7534998,0,4)]

theorem check2111 : base (2,((1,1),true)) = p2111 := by
  exact eq_of_beq (by decide +kernel)

def p2200 : Lin :=
  [(81,0,4), (42134,1,-4), (57882,1,4), (60586,0,8),
      (60634,0,4), (136270,0,-8), (5126486,2,-2), (5126494,1,-8),
      (5126574,1,-4), (5139310,0,-4), (5152078,0,-4), (5152142,0,-8),
      (5152222,0,-2), (5177854,0,-4), (5658330,2,2), (5658338,1,8),
      (5658418,1,4), (6904410,0,4), (8241882,0,8), (8274394,0,4),
      (104545882,0,2)]

theorem check2200 : base (2,((2,0),false)) = p2200 := by
  exact eq_of_beq (by decide +kernel)

def p2201 : Lin :=
  [(1378,0,-2), (42134,1,4), (44438,0,8), (44486,0,4),
      (51846,0,2), (57882,1,-4), (172898,0,-8), (5126486,2,2),
      (5126494,1,8), (5126574,1,4), (5658330,2,-2), (5658338,1,-8),
      (5658418,1,-4), (5671802,0,-4), (5685218,0,-4), (5685282,0,-8),
      (5685362,0,-2), (5712290,0,-4), (6287142,0,4), (7535046,0,8),
      (7566134,0,4), (99715526,0,2)]

theorem check2201 : base (2,((2,0),true)) = p2201 := by
  exact eq_of_beq (by decide +kernel)

def p3000 : Lin :=
  [(3,1,-56), (3,3,-8), (25,1,8), (25,2,8),
      (27,0,-200), (27,2,-56), (33,0,16), (81,0,8),
      (604,1,-16), (1378,1,4), (42068,1,-32), (42078,2,-4),
      (42086,1,-16), (42134,1,-8), (51204,1,-8), (51846,1,-4),
      (53796,1,-16), (54454,1,-8), (57818,1,8), (57826,1,4),
      (57826,2,4), (57834,1,16), (57882,1,8), (59188,0,-32),
      (59202,0,8), (60586,0,16), (60634,0,4), (65526,1,-4),
      (69958,0,-16), (72996,0,8), (73748,0,-8), (136270,0,-16),
      (144742,0,-8), (5152078,0,-4)]

theorem check3000 : base (3,((0,0),false)) = p3000 := by
  exact eq_of_beq (by decide +kernel)

def p3001 : Lin :=
  [(3,1,24), (3,3,8), (25,1,8), (25,2,-8),
      (27,2,56), (604,1,12), (606,1,4), (1378,1,-4),
      (42068,1,24), (42070,1,8), (42078,1,8), (42078,2,4),
      (42086,1,8), (42134,1,4), (51204,1,4), (51846,1,8),
      (53796,1,8), (54454,1,16), (57818,1,-8), (57826,1,-4),
      (57826,2,-4), (57834,1,-8), (57882,1,-4), (65526,1,12)]

theorem check3001 : base (3,((0,0),true)) = p3001 := by
  exact eq_of_beq (by decide +kernel)

def p3100 : Lin :=
  [(3,1,-6), (25,1,-2), (25,2,-2), (27,2,-6),
      (604,1,-3), (606,1,-2), (1378,1,1), (1710,1,-2),
      (42068,1,-6), (42070,1,-4), (42078,1,-2), (42078,2,-3),
      (42086,1,-6), (42134,1,-3), (51204,1,-1), (51846,1,-3),
      (53796,1,-2), (54454,1,-6), (57818,1,2), (57826,1,1),
      (57826,2,1), (57834,1,2), (57882,1,1), (65526,1,-3),
      (65526,2,-2), (65542,1,-4)]

theorem check3100 : base (3,((1,0),false)) = p3100 := by
  exact eq_of_beq (by decide +kernel)

def p3101 : Lin :=
  [(3,1,14), (25,1,-2), (25,2,2), (27,0,68),
      (27,2,6), (604,1,5), (1378,1,-1), (1710,1,2),
      (42068,1,10), (42078,2,3), (42086,1,10), (42134,1,5),
      (51204,1,3), (51846,1,1), (53796,1,6), (54454,1,2),
      (57818,1,-2), (57826,1,-1), (57826,2,-1), (57834,1,-6),
      (57882,1,-3), (59188,0,16), (59202,0,-4), (60586,0,-8),
      (60634,0,-2), (65526,1,1), (65526,2,2), (65542,1,4),
      (69958,0,8), (72996,0,-4), (73748,0,6), (79222,0,4),
      (87382,0,2), (136270,0,12), (144742,0,12), (675150,0,1),
      (5152078,0,3)]

theorem check3101 : base (3,((1,0),true)) = p3101 := by
  exact eq_of_beq (by decide +kernel)

def p3110 : Lin :=
  [(27,0,-12), (33,0,-4), (42068,1,-2), (42086,1,-6),
      (53796,1,-2), (57834,1,2), (59188,0,-6), (59202,0,2),
      (60586,0,2), (65542,1,-4), (69958,0,-2), (72996,0,2),
      (73748,0,-6), (79222,0,-4), (87382,0,-4), (136270,0,-6),
      (144742,0,-10)]

theorem check3110 : base (3,((1,1),false)) = p3110 := by
  exact eq_of_beq (by decide +kernel)

def p3111 : Lin :=
  [(42070,1,2), (42086,1,4), (54454,1,2), (65542,1,4)]

theorem check3111 : base (3,((1,1),true)) = p3111 := by
  exact eq_of_beq (by decide +kernel)

def p3200 : Lin :=
  [(27,0,-6), (81,0,-2), (604,1,-1), (1710,1,-2),
      (42134,1,-3), (51204,1,-1), (57882,1,1), (59188,0,-2),
      (60586,0,2), (60634,0,1), (69958,0,-2), (79222,0,-4),
      (136270,0,-6), (675150,0,-2), (5152078,0,-3)]

theorem check3200 : base (3,((2,0),false)) = p3200 := by
  exact eq_of_beq (by decide +kernel)

def p3201 : Lin :=
  [(606,1,1), (1710,1,2), (42134,1,2), (51846,1,1)]

theorem check3201 : base (3,((2,0),true)) = p3201 := by
  exact eq_of_beq (by decide +kernel)

def lookup (p : ℕ × Addr) :=
  if p = (2,((0,0),false)) then p2000 else
  if p = (2,((0,0),true)) then p2001 else
  if p = (2,((1,0),false)) then p2100 else
  if p = (2,((1,0),true)) then p2101 else
  if p = (2,((1,1),false)) then p2110 else
  if p = (2,((1,1),true)) then p2111 else
  if p = (2,((2,0),false)) then p2200 else
  if p = (2,((2,0),true)) then p2201 else
  if p = (3,((0,0),false)) then p3000 else
  if p = (3,((0,0),true)) then p3001 else
  if p = (3,((1,0),false)) then p3100 else
  if p = (3,((1,0),true)) then p3101 else
  if p = (3,((1,1),false)) then p3110 else
  if p = (3,((1,1),true)) then p3111 else
  if p = (3,((2,0),false)) then p3200 else
  if p = (3,((2,0),true)) then p3201 else
  base p

theorem lookup_step {p x : ℕ × Addr} {w v : Lin}
    (hw : base x = w) (hv : v = base p) : (if p = x then w else v) = base p := by
  split
  next h => exact hw.symm.trans (congrArg base h.symm)
  next => exact hv

theorem lookup_eq (p : ℕ × Addr) : lookup p = base p := by
  unfold lookup
  refine lookup_step check2000 ?_
  refine lookup_step check2001 ?_
  refine lookup_step check2100 ?_
  refine lookup_step check2101 ?_
  refine lookup_step check2110 ?_
  refine lookup_step check2111 ?_
  refine lookup_step check2200 ?_
  refine lookup_step check2201 ?_
  refine lookup_step check3000 ?_
  refine lookup_step check3001 ?_
  refine lookup_step check3100 ?_
  refine lookup_step check3101 ?_
  refine lookup_step check3110 ?_
  refine lookup_step check3111 ?_
  refine lookup_step check3200 ?_
  refine lookup_step check3201 ?_
  rfl

def byLocals (k : ℕ) : ℕ → Addr → Lin
  | 0, x => lookup (k,orient (preferred x home home) x)
  | m+1, x => mul (-1) (byLocals k m (join x east) ++ byLocals k m (join x north) ++
      byLocals k m (join x west) ++ byLocals k m (join x south))

theorem radialLocals (k m : ℕ) (x : Addr) : radialLin k m x = byLocals k m x := by
  induction m generalizing x with
  | zero => rw [byLocals,lookup_eq]; rfl
  | succ m ih => simp only [radialLin,byLocals,ih]

def fast (k m : ℕ) (b : Bool) :=
  compact (if b then mul (-1) (byLocals k m vertical) else byLocals k m home)

theorem fast_eq (k m : ℕ) (b : Bool) : row k m b = fast k m b := by
  simp only [row,fast,radialLocals]

end Lin
end Bilayer.Dynamic
