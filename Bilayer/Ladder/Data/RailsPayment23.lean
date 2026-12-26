module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.RailsCentre23
public import Bilayer.Ladder.Data.RailsWingR2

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
def cross23 := contractRow 32 2 centre23 R2p2
theorem crossed23 :
    Accurate 2 cross23 (viewMat table (fun b => diagonal (probIn b)) true false
      (centerBit 2) none) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle23 tapeR2p2
    (by decide) (by decide) rfl

theorem pay23 :
    charge 32 cross23 u2 round20 = 159857963407892938401168207881298227500245023454757840067453295536390409324573589759665317604761 ∧
    charge 32 cross23 u2 round21 = 62161066358486765884587005753043983091525926951309357999426230055039236008451581361334068183149 ∧
    charge 32 cross23 u2 round22 = 62090039289621713199955794954504688279295173757093225849217923836165030101894407320224376071504 := by decide +kernel

end SquareBand.Input.Rails
