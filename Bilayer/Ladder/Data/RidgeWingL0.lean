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

def L0p0 := inlet0
theorem tapeL0p0 : Tape64 true false (dropEdge true (dropEdge true (dropEdge true (leftPart table false 2))))
    (dropEdge true (dropEdge true (dropEdge true (leftPart table false 2)))) rho0 L0p0 :=
  Tape64.zero enter0

def L0p1 := quartet 48 0 6 L0p0
  (openLetters 48 true false raw0 (initial 2)) (openLetters 48 true false raw0 (initial 2))
theorem tapeL0p1 : Tape64 true false (dropEdge true (dropEdge true (leftPart table false 2)))
    (dropEdge true (dropEdge true (leftPart table false 2))) rho0 L0p1 :=
  Tape64.advance (g := 6) tapeL0p0 tag0 tag0 (by decide) (by decide) (by decide +kernel)

def L0p2 := quartet 48 1 8 L0p1
  (openLetters 48 true false raw1 (initial 2)) (openLetters 48 true false raw1 (initial 2))
theorem tapeL0p2 : Tape64 true false (dropEdge true (leftPart table false 2))
    (dropEdge true (leftPart table false 2)) rho0 L0p2 :=
  Tape64.advance (g := 8) tapeL0p1 tag1 tag1 (by decide) (by decide) (by decide +kernel)

end SquareBand.Input.Ridge
