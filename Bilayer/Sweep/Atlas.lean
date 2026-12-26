module

public import Bilayer.Sweep.Tables
public import Bilayer.Sweep.Chart

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Sweep
open Translation Response Bilayer.Order

variable {P : Period} {n : ℕ} {g : ℝ}

open RP (Link)

/-! # Certification of all five directions -/

def atlas : Fin 5 → Atlas := ![
  ![((0,0),false),
    ((0,0),true),
    ((0,1),false),
    ((0,1),true),
    ((0,2),false),
    ((0,2),true),
    ((0,-2),false),
    ((0,-2),true),
    ((0,-1),false),
    ((0,-1),true),
    ((1,0),false),
    ((1,0),true),
    ((1,1),false),
    ((1,1),true),
    ((1,-1),false),
    ((1,-1),true),
    ((2,0),false),
    ((2,0),true),
    ((-2,0),false),
    ((-2,0),true),
    ((-1,0),false),
    ((-1,0),true),
    ((-1,1),false),
    ((-1,1),true),
    ((-1,-1),false),
    ((-1,-1),true)],
  ![((0,0),false),
    ((-1,0),true),
    ((0,0),true),
    ((0,-1),false),
    ((0,-1),true),
    ((0,-2),false),
    ((0,2),false),
    ((0,1),false),
    ((0,1),true),
    ((-1,0),false),
    ((-1,-1),false),
    ((-1,-1),true),
    ((-1,-2),true),
    ((-1,2),true),
    ((-1,1),false),
    ((-1,1),true),
    ((-2,0),false),
    ((-2,0),true),
    ((-2,-1),true),
    ((-2,1),true),
    ((-3,0),true),
    ((2,0),false),
    ((1,0),false),
    ((1,0),true),
    ((1,-1),false),
    ((1,1),false)],
  ![((0,0),false),
    ((0,-1),true),
    ((0,0),true),
    ((1,0),false),
    ((1,0),true),
    ((2,0),false),
    ((-2,0),false),
    ((-1,0),false),
    ((-1,0),true),
    ((0,-1),false),
    ((1,-1),false),
    ((1,-1),true),
    ((2,-1),true),
    ((-2,-1),true),
    ((-1,-1),false),
    ((-1,-1),true),
    ((0,-2),false),
    ((0,-2),true),
    ((1,-2),true),
    ((-1,-2),true),
    ((0,-3),true),
    ((0,2),false),
    ((0,1),false),
    ((0,1),true),
    ((1,1),false),
    ((-1,1),false)],
  ![((0,0),false),
    ((1,0),true),
    ((0,0),true),
    ((0,1),false),
    ((0,1),true),
    ((0,2),false),
    ((0,-2),false),
    ((0,-1),false),
    ((0,-1),true),
    ((1,0),false),
    ((1,1),false),
    ((1,1),true),
    ((1,2),true),
    ((1,-2),true),
    ((1,-1),false),
    ((1,-1),true),
    ((2,0),false),
    ((2,0),true),
    ((2,1),true),
    ((2,-1),true),
    ((3,0),true),
    ((-2,0),false),
    ((-1,0),false),
    ((-1,0),true),
    ((-1,1),false),
    ((-1,-1),false)],
  ![((0,0),false),
    ((0,1),true),
    ((0,0),true),
    ((-1,0),false),
    ((-1,0),true),
    ((-2,0),false),
    ((2,0),false),
    ((1,0),false),
    ((1,0),true),
    ((0,1),false),
    ((-1,1),false),
    ((-1,1),true),
    ((-2,1),true),
    ((2,1),true),
    ((1,1),false),
    ((1,1),true),
    ((0,2),false),
    ((0,2),true),
    ((-1,2),true),
    ((1,2),true),
    ((0,3),true),
    ((0,-2),false),
    ((0,-1),false),
    ((0,-1),true),
    ((-1,-1),false),
    ((1,-1),false)]]

def isRung (d : Fin 5) := decide (d = 0)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem atlas_layout (d : Fin 5) :
    Layout (atlas d) d (outer (isRung d)) (inner (isRung d)) := by
  fin_cases d <;> decide +kernel

end Bilayer.Sweep
