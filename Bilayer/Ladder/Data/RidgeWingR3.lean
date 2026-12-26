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

def R3p0 := exitRows
theorem tapeR3p0 : Tape64 false true (dropEdge false (dropEdge false (rightPart table true 2)))
    (dropEdge false (dropEdge false (rightPart table true 2))) 1 R3p0 :=
  Tape64.zero exitOk

def R3p1 := quartet 48 0 6 R3p0
  (openLetters 48 false true raw1 (initial 2)) (openLetters 48 false true raw1 (initial 2))
theorem tapeR3p1 : Tape64 false true (dropEdge false (rightPart table true 2))
    (dropEdge false (rightPart table true 2)) 1 R3p1 :=
  Tape64.advance (g := 6) tapeR3p0 tag1 tag1 (by decide) (by decide) (by decide +kernel)

def R3p2 := quartet 48 1 8 R3p1
  (openLetters 48 false true raw0 (initial 2)) (openLetters 48 false true raw0 (initial 2))
theorem tapeR3p2 : Tape64 false true (rightPart table true 2)
    (rightPart table true 2) 1 R3p2 :=
  Tape64.advance (g := 8) tapeR3p1 tag0 tag0 (by decide) (by decide) (by decide +kernel)

end SquareBand.Input.Ridge
