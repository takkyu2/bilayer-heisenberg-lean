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

def R0p0 := exitRows
theorem tapeR0p0 : Tape64 false false (dropEdge false (dropEdge false (rightPart table false 2)))
    (dropEdge false (dropEdge false (rightPart table false 2))) 1 R0p0 :=
  Tape64.zero exitOk

def R0p1 := quartet 48 0 6 R0p0
  (openLetters 48 false false raw0 (initial 2)) (openLetters 48 false false raw0 (initial 2))
theorem tapeR0p1 : Tape64 false false (dropEdge false (rightPart table false 2))
    (dropEdge false (rightPart table false 2)) 1 R0p1 :=
  Tape64.advance (g := 6) tapeR0p0 tag0 tag0 (by decide) (by decide) (by decide +kernel)

def R0p2 := quartet 48 1 8 R0p1
  (openLetters 48 false false raw1 (initial 2)) (openLetters 48 false false raw1 (initial 2))
theorem tapeR0p2 : Tape64 false false (rightPart table false 2)
    (rightPart table false 2) 1 R0p2 :=
  Tape64.advance (g := 8) tapeR0p1 tag1 tag1 (by decide) (by decide) (by decide +kernel)

end SquareBand.Input.Ridge
