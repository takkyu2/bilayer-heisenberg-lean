module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.SpurCentre23
public import Bilayer.Ladder.Data.SpurWingR2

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
def cross23 := contractRow 32 2 centre23 R2p2
theorem crossed23 :
    Accurate 2 cross23 (viewMat table (fun b => diagonal (probIn b)) true false
      (centerBit 2) none) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle23 tapeR2p2
    (by decide) (by decide) rfl

theorem pay23 :
    charge 32 cross23 u2 round20 = 158110578729525595079872194957798196272965946650826867003084051236074359673922340699985726523304 ∧
    charge 32 cross23 u2 round21 = 62124965428950528817922175900966765795551851398014324465300757677544893442757138593283296257775 ∧
    charge 32 cross23 u2 round22 = 62026399000050635113195046144928680008955606039135794353934558677436066281051014797456788491296 := by decide +kernel

end SquareBand.Input.Spur
