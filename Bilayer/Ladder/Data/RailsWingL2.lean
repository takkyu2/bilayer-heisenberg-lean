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

def L2p0 := inlet1
theorem tapeL2p0 : Tape true false (dropEdge true (dropEdge true (dropEdge true (leftPart table true 2))))
    (dropEdge true (dropEdge true (dropEdge true (leftPart table true 2)))) rho1 L2p0 :=
  Tape.zero enter1

def L2p1 := quartet 32 0 5 L2p0
  (openLetters 32 true false raw1 (initial 2)) (openLetters 32 true false raw1 (initial 2))
theorem tapeL2p1 : Tape true false (dropEdge true (dropEdge true (leftPart table true 2)))
    (dropEdge true (dropEdge true (leftPart table true 2))) rho1 L2p1 :=
  Tape.advance (g := 5) tapeL2p0 tag1 tag1 (by decide) (by decide) (by decide +kernel)

def L2p2 := quartet 32 1 7 L2p1
  (openLetters 32 true false raw0 (initial 2)) (openLetters 32 true false raw0 (initial 2))
theorem tapeL2p2 : Tape true false (dropEdge true (leftPart table true 2))
    (dropEdge true (leftPart table true 2)) rho1 L2p2 :=
  Tape.advance (g := 7) tapeL2p1 tag0 tag0 (by decide) (by decide) (by decide +kernel)

end SquareBand.Input.Rails
