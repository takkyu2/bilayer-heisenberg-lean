module

public import Bilayer.Ladder.Data.RidgeWingL0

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
def centre02 := quartet 48 2 10 L0p2
  (openLetters 48 true false raw0 (initial 2)) (openLetters 48 true false raw0 (toggle 2 (tip 2 false) (initial 2)))

theorem paid02 : approved 48 2 10 L0p2
  (openLetters 48 true false raw0 (initial 2)) (openLetters 48 true false raw0 (toggle 2 (tip 2 false) (initial 2))) = true := by decide +kernel

theorem middle02 :
    Tape64 true false (leftPart table false 2) (leftHit table false false 2 (some 2))
      rho0 centre02 :=
  last_tape64 (a := (some 2)) tapeL0p2 tag0 (tag0.hit 2 (tip 2 false)) (by decide) (by decide) paid02

end SquareBand.Input.Ridge
