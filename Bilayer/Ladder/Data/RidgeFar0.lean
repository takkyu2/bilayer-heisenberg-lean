module

public import Bilayer.Ladder.Transit
public import Bilayer.Ladder.Data.RidgeBulk0
public import Bilayer.Ladder.Data.RidgeBulk1

@[expose] public section
noncomputable section

open Matrix SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Strip.Test
open scoped Kronecker

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option exponentiation.threshold 1048576

namespace SquareBand.Input.Ridge

open SquareBand.Film SquareBand.Strip.Transfer Bilayer.Ladder

def Af000 := closedStep64 48 true Ah000 raw1 (initial 2)
theorem readAf000 :
    Reading64 true 2 (send (table true) (table true)
      (send (table false) (hit 0 0 (table false)) rho0)) Af000 :=
  go_twice64 tag1 readAh000 (by decide) (by decide +kernel)

theorem sumf000 : price64 48 Af000 Bh100 = 215857419513158927931854860405310586118087221515309 := by decide +kernel

theorem bondf000 :
    (5769360931/10^10) ≤ raw table (fun b => diagonal (probIn b)) false
      (dot (0 : Fin 3) 0 0 * dot 2 0 0) := by
  rw [far_trace _ (table_ok.prior false).2]
  exact Reading64.bound readAf000 readBh100 (by decide) (by decide) (by decide)
    sumf000 (by norm_num)

def Af001 := closedStep64 48 true Ah001 raw1 (initial 2)
theorem readAf001 :
    Reading64 true 2 (send (table true) (table true)
      (send (table false) (hit 0 1 (table false)) rho0)) Af001 :=
  go_twice64 tag1 readAh001 (by decide) (by decide +kernel)

theorem sumf001 : price64 48 Af001 Bh101 = 215373651211028777329552417158468692081045695912695 := by decide +kernel

theorem bondf001 :
    (5756430943/10^10) ≤ raw table (fun b => diagonal (probIn b)) false
      (dot (0 : Fin 3) 1 0 * dot 2 1 0) := by
  rw [far_trace _ (table_ok.prior false).2]
  exact Reading64.bound readAf001 readBh101 (by decide) (by decide) (by decide)
    sumf001 (by norm_num)

def Af010 := closedStep64 48 true Ah010 raw1 (initial 2)
theorem readAf010 :
    Reading64 true 2 (send (table true) (table true)
      (send (table false) (hit 1 0 (table false)) rho0)) Af010 :=
  go_twice64 tag1 readAh010 (by decide) (by decide +kernel)

theorem sumf010 : price64 48 Af010 Bh110 = 87901513576068696342710798788918428284801593742762 := by decide +kernel

theorem bondf010 :
    (2349400633/10^10) ≤ raw table (fun b => diagonal (probIn b)) false
      (dot (0 : Fin 3) 0 1 * dot 2 0 1) := by
  rw [far_trace _ (table_ok.prior false).2]
  exact Reading64.bound readAf010 readBh110 (by decide) (by decide) (by decide)
    sumf010 (by norm_num)

def Af011 := closedStep64 48 true Ah011 raw1 (initial 2)
theorem readAf011 :
    Reading64 true 2 (send (table true) (table true)
      (send (table false) (hit 1 1 (table false)) rho0)) Af011 :=
  go_twice64 tag1 readAh011 (by decide) (by decide +kernel)

theorem sumf011 : price64 48 Af011 Bh111 = 87969885403284419277249845590512561193443084467983 := by decide +kernel

theorem bondf011 :
    (2351228051/10^10) ≤ raw table (fun b => diagonal (probIn b)) false
      (dot (0 : Fin 3) 1 1 * dot 2 1 1) := by
  rw [far_trace _ (table_ok.prior false).2]
  exact Reading64.bound readAf011 readBh111 (by decide) (by decide) (by decide)
    sumf011 (by norm_num)

def Af020 := closedStep64 48 true Ah020 raw1 (initial 2)
theorem readAf020 :
    Reading64 true 2 (send (table true) (table true)
      (send (table false) (hit 2 0 (table false)) rho0)) Af020 :=
  go_twice64 tag1 readAh020 (by decide) (by decide +kernel)

theorem sumf020 : price64 48 Af020 Bh120 = 87821678072325503948427177645338906309910541448866 := by decide +kernel

theorem bondf020 :
    (2347266818/10^10) ≤ raw table (fun b => diagonal (probIn b)) false
      (dot (0 : Fin 3) 0 2 * dot 2 0 2) := by
  rw [far_trace _ (table_ok.prior false).2]
  exact Reading64.bound readAf020 readBh120 (by decide) (by decide) (by decide)
    sumf020 (by norm_num)

def Af021 := closedStep64 48 true Ah021 raw1 (initial 2)
theorem readAf021 :
    Reading64 true 2 (send (table true) (table true)
      (send (table false) (hit 2 1 (table false)) rho0)) Af021 :=
  go_twice64 tag1 readAh021 (by decide) (by decide +kernel)

theorem sumf021 : price64 48 Af021 Bh121 = 87868811492566356002615066190048709711121932059773 := by decide +kernel

theorem bondf021 :
    (2348526583/10^10) ≤ raw table (fun b => diagonal (probIn b)) false
      (dot (0 : Fin 3) 1 2 * dot 2 1 2) := by
  rw [far_trace _ (table_ok.prior false).2]
  exact Reading64.bound readAf021 readBh121 (by decide) (by decide) (by decide)
    sumf021 (by norm_num)

end SquareBand.Input.Ridge
