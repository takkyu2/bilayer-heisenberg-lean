module

public import Bilayer.Ladder.Data.RailsLabels

@[expose] public section
noncomputable section

open Matrix SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Strip.Test
open scoped Kronecker

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option exponentiation.threshold 1048576

namespace SquareBand.Input.Rails

open SquareBand.Film

def L3p0 := inlet1
theorem tapeL3p0 : Tape true true (dropEdge true (dropEdge true (dropEdge true (leftPart table true 2))))
    (dropEdge true (dropEdge true (dropEdge true (leftPart table true 2)))) rho1 L3p0 :=
  Tape.zero enter1

def L3p1 := quartet 32 0 5 L3p0
  (openLetters 32 true true raw1 (initial 2)) (openLetters 32 true true raw1 (initial 2))
theorem tapeL3p1 : Tape true true (dropEdge true (dropEdge true (leftPart table true 2)))
    (dropEdge true (dropEdge true (leftPart table true 2))) rho1 L3p1 :=
  Tape.advance (g := 5) tapeL3p0 tag1 tag1 (by decide) (by decide) (by decide +kernel)

def L3p2 := quartet 32 1 7 L3p1
  (openLetters 32 true true raw0 (initial 2)) (openLetters 32 true true raw0 (initial 2))
theorem tapeL3p2 : Tape true true (dropEdge true (leftPart table true 2))
    (dropEdge true (leftPart table true 2)) rho1 L3p2 :=
  Tape.advance (g := 7) tapeL3p1 tag0 tag0 (by decide) (by decide) (by decide +kernel)

end SquareBand.Input.Rails
