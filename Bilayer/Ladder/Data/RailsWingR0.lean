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

def R0p0 := exitRows
theorem tapeR0p0 : Tape false false (dropEdge false (dropEdge false (rightPart table false 2)))
    (dropEdge false (dropEdge false (rightPart table false 2))) 1 R0p0 :=
  Tape.zero exitOk

def R0p1 := quartet 32 0 5 R0p0
  (openLetters 32 false false raw0 (initial 2)) (openLetters 32 false false raw0 (initial 2))
theorem tapeR0p1 : Tape false false (dropEdge false (rightPart table false 2))
    (dropEdge false (rightPart table false 2)) 1 R0p1 :=
  Tape.advance (g := 5) tapeR0p0 tag0 tag0 (by decide) (by decide) (by decide +kernel)

def R0p2 := quartet 32 1 7 R0p1
  (openLetters 32 false false raw1 (initial 2)) (openLetters 32 false false raw1 (initial 2))
theorem tapeR0p2 : Tape false false (rightPart table false 2)
    (rightPart table false 2) 1 R0p2 :=
  Tape.advance (g := 7) tapeR0p1 tag1 tag1 (by decide) (by decide) (by decide +kernel)

end SquareBand.Input.Rails
