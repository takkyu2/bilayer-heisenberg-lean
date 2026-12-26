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

def L3p0 := inlet1
theorem tapeL3p0 : Tape64 true true (dropEdge true (dropEdge true (dropEdge true (leftPart table true 2))))
    (dropEdge true (dropEdge true (dropEdge true (leftPart table true 2)))) rho1 L3p0 :=
  Tape64.zero enter1

def L3p1 := quartet 48 0 6 L3p0
  (openLetters 48 true true raw1 (initial 2)) (openLetters 48 true true raw1 (initial 2))
theorem tapeL3p1 : Tape64 true true (dropEdge true (dropEdge true (leftPart table true 2)))
    (dropEdge true (dropEdge true (leftPart table true 2))) rho1 L3p1 :=
  Tape64.advance (g := 6) tapeL3p0 tag1 tag1 (by decide) (by decide) (by decide +kernel)

def L3p2 := quartet 48 1 8 L3p1
  (openLetters 48 true true raw0 (initial 2)) (openLetters 48 true true raw0 (initial 2))
theorem tapeL3p2 : Tape64 true true (dropEdge true (leftPart table true 2))
    (dropEdge true (leftPart table true 2)) rho1 L3p2 :=
  Tape64.advance (g := 8) tapeL3p1 tag0 tag0 (by decide) (by decide) (by decide +kernel)

end SquareBand.Input.Ridge
