module

public import Bilayer.Ladder.Transit
public import Bilayer.Ladder.Data.SpurBulk0
public import Bilayer.Ladder.Data.SpurBulk1

@[expose] public section
noncomputable section

open Matrix SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Strip.Test
open scoped Kronecker

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option exponentiation.threshold 1048576

namespace SquareBand.Input.Spur

open SquareBand.Film SquareBand.Strip.Transfer Bilayer.Ladder

def Af000 := closedStep 32 true Ah000 raw1 (initial 2)
theorem readAf000 :
    Reading true 2 (send (table true) (table true)
      (send (table false) (hit 0 0 (table false)) rho0)) Af000 :=
  go_twice tag1 readAh000 (by decide) (by decide +kernel)

theorem sumf000 : price 32 Af000 Bh100 = 222772627957561293948856855963818125891675110662233 := by decide +kernel

theorem bondf000 :
    (5954188182/10^10) ≤ raw table (fun b => diagonal (probIn b)) false
      (dot (0 : Fin 3) 0 0 * dot 2 0 0) := by
  rw [far_trace _ (table_ok.prior false).2]
  exact Reading.bound readAf000 readBh100 (by decide) (by decide) (by decide)
    sumf000 (by norm_num)

def Af001 := closedStep 32 true Ah001 raw1 (initial 2)
theorem readAf001 :
    Reading true 2 (send (table true) (table true)
      (send (table false) (hit 0 1 (table false)) rho0)) Af001 :=
  go_twice tag1 readAh001 (by decide) (by decide +kernel)

theorem sumf001 : price 32 Af001 Bh101 = 222328736173290053798056181411973305883919705686912 := by decide +kernel

theorem bondf001 :
    (5942323999/10^10) ≤ raw table (fun b => diagonal (probIn b)) false
      (dot (0 : Fin 3) 1 0 * dot 2 1 0) := by
  rw [far_trace _ (table_ok.prior false).2]
  exact Reading.bound readAf001 readBh101 (by decide) (by decide) (by decide)
    sumf001 (by norm_num)

def Af010 := closedStep 32 true Ah010 raw1 (initial 2)
theorem readAf010 :
    Reading true 2 (send (table true) (table true)
      (send (table false) (hit 1 0 (table false)) rho0)) Af010 :=
  go_twice tag1 readAh010 (by decide) (by decide +kernel)

theorem sumf010 : price 32 Af010 Bh110 = 88022382071188913061303051032173545219861322833686 := by decide +kernel

theorem bondf010 :
    (2352631163/10^10) ≤ raw table (fun b => diagonal (probIn b)) false
      (dot (0 : Fin 3) 0 1 * dot 2 0 1) := by
  rw [far_trace _ (table_ok.prior false).2]
  exact Reading.bound readAf010 readBh110 (by decide) (by decide) (by decide)
    sumf010 (by norm_num)

def Af011 := closedStep 32 true Ah011 raw1 (initial 2)
theorem readAf011 :
    Reading true 2 (send (table true) (table true)
      (send (table false) (hit 1 1 (table false)) rho0)) Af011 :=
  go_twice tag1 readAh011 (by decide) (by decide +kernel)

theorem sumf011 : price 32 Af011 Bh111 = 87676821101433292324172727766522073885225721233367 := by decide +kernel

theorem bondf011 :
    (2343395132/10^10) ≤ raw table (fun b => diagonal (probIn b)) false
      (dot (0 : Fin 3) 1 1 * dot 2 1 1) := by
  rw [far_trace _ (table_ok.prior false).2]
  exact Reading.bound readAf011 readBh111 (by decide) (by decide) (by decide)
    sumf011 (by norm_num)

def Af020 := closedStep 32 true Ah020 raw1 (initial 2)
theorem readAf020 :
    Reading true 2 (send (table true) (table true)
      (send (table false) (hit 2 0 (table false)) rho0)) Af020 :=
  go_twice tag1 readAh020 (by decide) (by decide +kernel)

theorem sumf020 : price 32 Af020 Bh120 = 87940100453243898838406381326018961066734266989337 := by decide +kernel

theorem bondf020 :
    (2350431969/10^10) ≤ raw table (fun b => diagonal (probIn b)) false
      (dot (0 : Fin 3) 0 2 * dot 2 0 2) := by
  rw [far_trace _ (table_ok.prior false).2]
  exact Reading.bound readAf020 readBh120 (by decide) (by decide) (by decide)
    sumf020 (by norm_num)

def Af021 := closedStep 32 true Ah021 raw1 (initial 2)
theorem readAf021 :
    Reading true 2 (send (table true) (table true)
      (send (table false) (hit 2 1 (table false)) rho0)) Af021 :=
  go_twice tag1 readAh021 (by decide) (by decide +kernel)

theorem sumf021 : price 32 Af021 Bh121 = 88194815610552250296184309313072516324239442484715 := by decide +kernel

theorem bondf021 :
    (2357239906/10^10) ≤ raw table (fun b => diagonal (probIn b)) false
      (dot (0 : Fin 3) 1 2 * dot 2 1 2) := by
  rw [far_trace _ (table_ok.prior false).2]
  exact Reading.bound readAf021 readBh121 (by decide) (by decide) (by decide)
    sumf021 (by norm_num)

end SquareBand.Input.Spur
