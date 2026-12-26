module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.RailsCentre33
public import Bilayer.Ladder.Data.RailsWingR3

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
def cross33 := contractRow 32 2 centre33 R3p2
theorem crossed33 :
    Accurate 2 cross33 (viewMat table (fun b => diagonal (probIn b)) true true
      (centerBit 2) none) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle33 tapeR3p2
    (by decide) (by decide) rfl

theorem pay33 :
    charge 32 cross33 u3 round30 = 159571882454245354157637156034207317522254955409356868583912667348436553396139568595019833525596 ∧
    charge 32 cross33 u3 round31 = 62210551548157411200306491983071249189348116975089946443712177491943125453384619682774836000013 ∧
    charge 32 cross33 u3 round32 = 60702590189095633022308594501248900573158347963947885829544188011380595976459309267765493490712 := by decide +kernel

end SquareBand.Input.Rails
