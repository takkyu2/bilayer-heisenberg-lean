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

def Af100 := closedStep 32 true Ah100 raw0 (initial 2)
theorem readAf100 :
    Reading true 2 (send (table false) (table false)
      (send (table true) (hit 0 0 (table true)) rho1)) Af100 :=
  go_twice tag0 readAh100 (by decide) (by decide +kernel)

theorem sumf100 : price 32 Af100 Bh000 = 222767764793524189000223212715258077072444694105617 := by decide +kernel

theorem bondf100 :
    (5954058201/10^10) ≤ raw table (fun b => diagonal (probIn b)) true
      (dot (0 : Fin 3) 0 0 * dot 2 0 0) := by
  rw [far_trace _ (table_ok.prior true).2]
  exact Reading.bound readAf100 readBh000 (by decide) (by decide) (by decide)
    sumf100 (by norm_num)

def Af101 := closedStep 32 true Ah101 raw0 (initial 2)
theorem readAf101 :
    Reading true 2 (send (table false) (table false)
      (send (table true) (hit 0 1 (table true)) rho1)) Af101 :=
  go_twice tag0 readAh101 (by decide) (by decide +kernel)

theorem sumf101 : price 32 Af101 Bh001 = 222329422644613494866495534102395376815023243637493 := by decide +kernel

theorem bondf101 :
    (5942342347/10^10) ≤ raw table (fun b => diagonal (probIn b)) true
      (dot (0 : Fin 3) 1 0 * dot 2 1 0) := by
  rw [far_trace _ (table_ok.prior true).2]
  exact Reading.bound readAf101 readBh001 (by decide) (by decide) (by decide)
    sumf101 (by norm_num)

def Af110 := closedStep 32 true Ah110 raw0 (initial 2)
theorem readAf110 :
    Reading true 2 (send (table false) (table false)
      (send (table true) (hit 1 0 (table true)) rho1)) Af110 :=
  go_twice tag0 readAh110 (by decide) (by decide +kernel)

theorem sumf110 : price 32 Af110 Bh010 = 88049719889043669444007283711159323295232685478133 := by decide +kernel

theorem bondf110 :
    (2353361839/10^10) ≤ raw table (fun b => diagonal (probIn b)) true
      (dot (0 : Fin 3) 0 1 * dot 2 0 1) := by
  rw [far_trace _ (table_ok.prior true).2]
  exact Reading.bound readAf110 readBh010 (by decide) (by decide) (by decide)
    sumf110 (by norm_num)

def Af111 := closedStep 32 true Ah111 raw0 (initial 2)
theorem readAf111 :
    Reading true 2 (send (table false) (table false)
      (send (table true) (hit 1 1 (table true)) rho1)) Af111 :=
  go_twice tag0 readAh111 (by decide) (by decide +kernel)

theorem sumf111 : price 32 Af111 Bh011 = 88306275920727907835692429926863669703694467587741 := by decide +kernel

theorem bondf111 :
    (2360218978/10^10) ≤ raw table (fun b => diagonal (probIn b)) true
      (dot (0 : Fin 3) 1 1 * dot 2 1 1) := by
  rw [far_trace _ (table_ok.prior true).2]
  exact Reading.bound readAf111 readBh011 (by decide) (by decide) (by decide)
    sumf111 (by norm_num)

def Af120 := closedStep 32 true Ah120 raw0 (initial 2)
theorem readAf120 :
    Reading true 2 (send (table false) (table false)
      (send (table true) (hit 2 0 (table true)) rho1)) Af120 :=
  go_twice tag0 readAh120 (by decide) (by decide +kernel)

theorem sumf120 : price 32 Af120 Bh020 = 87910419521124549653601821680328354257885690811516 := by decide +kernel

theorem bondf120 :
    (2349638668/10^10) ≤ raw table (fun b => diagonal (probIn b)) true
      (dot (0 : Fin 3) 0 2 * dot 2 0 2) := by
  rw [far_trace _ (table_ok.prior true).2]
  exact Reading.bound readAf120 readBh020 (by decide) (by decide) (by decide)
    sumf120 (by norm_num)

def Af121 := closedStep 32 true Ah121 raw0 (initial 2)
theorem readAf121 :
    Reading true 2 (send (table false) (table false)
      (send (table true) (hit 2 1 (table true)) rho1)) Af121 :=
  go_twice tag0 readAh121 (by decide) (by decide +kernel)

theorem sumf121 : price 32 Af121 Bh021 = 87569873370944835961810693892535832256356779874245 := by decide +kernel

theorem bondf121 :
    (2340536671/10^10) ≤ raw table (fun b => diagonal (probIn b)) true
      (dot (0 : Fin 3) 1 2 * dot 2 1 2) := by
  rw [far_trace _ (table_ok.prior true).2]
  exact Reading.bound readAf121 readBh021 (by decide) (by decide) (by decide)
    sumf121 (by norm_num)

end SquareBand.Input.Spur
