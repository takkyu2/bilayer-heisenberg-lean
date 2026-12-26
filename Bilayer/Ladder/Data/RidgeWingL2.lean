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

def L2p0 := inlet1
theorem tapeL2p0 : Tape64 true false (dropEdge true (dropEdge true (dropEdge true (leftPart table true 2))))
    (dropEdge true (dropEdge true (dropEdge true (leftPart table true 2)))) rho1 L2p0 :=
  Tape64.zero enter1

def L2p1 := quartet 48 0 6 L2p0
  (openLetters 48 true false raw1 (initial 2)) (openLetters 48 true false raw1 (initial 2))
theorem tapeL2p1 : Tape64 true false (dropEdge true (dropEdge true (leftPart table true 2)))
    (dropEdge true (dropEdge true (leftPart table true 2))) rho1 L2p1 :=
  Tape64.advance (g := 6) tapeL2p0 tag1 tag1 (by decide) (by decide) (by decide +kernel)

def L2p2 := quartet 48 1 8 L2p1
  (openLetters 48 true false raw0 (initial 2)) (openLetters 48 true false raw0 (initial 2))
theorem tapeL2p2 : Tape64 true false (dropEdge true (leftPart table true 2))
    (dropEdge true (leftPart table true 2)) rho1 L2p2 :=
  Tape64.advance (g := 8) tapeL2p1 tag0 tag0 (by decide) (by decide) (by decide +kernel)

end SquareBand.Input.Ridge
