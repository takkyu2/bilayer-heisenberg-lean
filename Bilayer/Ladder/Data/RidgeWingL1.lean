module

public import Bilayer.Ladder.Data.RidgeLabels

@[expose] public section
noncomputable section

open Matrix SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Strip.Test
open scoped Kronecker

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option exponentiation.threshold 1048576

namespace SquareBand.Input.Ridge

open SquareBand.Film

def L1p0 := inlet0
theorem tapeL1p0 : Tape64 true true (dropEdge true (dropEdge true (dropEdge true (leftPart table false 2))))
    (dropEdge true (dropEdge true (dropEdge true (leftPart table false 2)))) rho0 L1p0 :=
  Tape64.zero enter0

def L1p1 := quartet 48 0 6 L1p0
  (openLetters 48 true true raw0 (initial 2)) (openLetters 48 true true raw0 (initial 2))
theorem tapeL1p1 : Tape64 true true (dropEdge true (dropEdge true (leftPart table false 2)))
    (dropEdge true (dropEdge true (leftPart table false 2))) rho0 L1p1 :=
  Tape64.advance (g := 6) tapeL1p0 tag0 tag0 (by decide) (by decide) (by decide +kernel)

def L1p2 := quartet 48 1 8 L1p1
  (openLetters 48 true true raw1 (initial 2)) (openLetters 48 true true raw1 (initial 2))
theorem tapeL1p2 : Tape64 true true (dropEdge true (leftPart table false 2))
    (dropEdge true (leftPart table false 2)) rho0 L1p2 :=
  Tape64.advance (g := 8) tapeL1p1 tag1 tag1 (by decide) (by decide) (by decide +kernel)

end SquareBand.Input.Ridge
