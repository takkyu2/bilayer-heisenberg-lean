module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.SpurCentre33
public import Bilayer.Ladder.Data.SpurWingR3

@[expose] public section
noncomputable section

open Matrix SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Strip.Test
open scoped Kronecker

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option exponentiation.threshold 1048576

namespace SquareBand.Input.Spur

open SquareBand.Film
def cross33 := contractRow 32 2 centre33 R3p2
theorem crossed33 :
    Accurate 2 cross33 (viewMat table (fun b => diagonal (probIn b)) true true
      (centerBit 2) none) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle33 tapeR3p2
    (by decide) (by decide) rfl

theorem pay33 :
    charge 32 cross33 u3 round30 = 157657376973806195193859561422723429970275590557036327432164726456058992677796789659026305949196 ∧
    charge 32 cross33 u3 round31 = 62264548281806685961811274251557075647430937160333304891113428493785071248213008245042214889919 ∧
    charge 32 cross33 u3 round32 = 61177553480824880324568929104805683766532227727210143073537238876295540773774582543321876101482 := by decide +kernel

end SquareBand.Input.Spur
