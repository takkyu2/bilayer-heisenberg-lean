module

public import Bilayer.Ladder.Transit64
public import Bilayer.Ladder.Data.RidgeTable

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

theorem tag0 : Labeled64 48 raw0 (table false) (initial 2) :=
  labeled64 (by decide) (by decide +kernel) raw0_length (table_ok.capacity false)
def inlet0 := inlet 48 p0
theorem enter0 : Seed64 true rho0 inlet0 := seed_in64 level0

theorem tag1 : Labeled64 48 raw1 (table true) (initial 2) :=
  labeled64 (by decide) (by decide +kernel) raw1_length (table_ok.capacity true)
def inlet1 := inlet 48 p1
theorem enter1 : Seed64 true rho1 inlet1 := seed_in64 level1

def exitRows := outlet 48
theorem exitOk : Seed64 false (1 : SquareBand.Bath.Mat (Fin 48)) exitRows := seed_out64 48

end SquareBand.Input.Ridge
