module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.RidgeCentre23
public import Bilayer.Ladder.Data.RidgeWingR2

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
def cross23 := contractRow64 48 2 centre23 R2p2
theorem crossed23 :
    Accurate 2 cross23 (viewMat table (fun b => diagonal (probIn b)) true false
      (centerBit 2) none) :=
  Tape64.accurate (ρ := fun b => diagonal (probIn b)) middle23 tapeR2p2
    (by decide) (by decide) rfl

theorem pay23 :
    charge 32 cross23 u2 round20 = 153185837723136016568959531182096753580424959060748140620217265757883954870846279788175246835718 ∧
    charge 32 cross23 u2 round21 = 61807935332208387684268388751960294683347095432363378994299114180764120684962912357508254151095 ∧
    charge 32 cross23 u2 round22 = 61678953967440842504156163017502928839719632580727226278255161336419830037283284187461555445934 := by decide +kernel

end SquareBand.Input.Ridge
