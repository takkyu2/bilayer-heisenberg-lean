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

def Af100 := closedStep64 48 true Ah100 raw0 (initial 2)
theorem readAf100 :
    Reading64 true 2 (send (table false) (table false)
      (send (table true) (hit 0 0 (table true)) rho1)) Af100 :=
  go_twice64 tag0 readAh100 (by decide) (by decide +kernel)

theorem sumf100 : price64 48 Af100 Bh000 = 215857436865030348182014320611999288174922526685354 := by decide +kernel

theorem bondf100 :
    (5769361395/10^10) ≤ raw table (fun b => diagonal (probIn b)) true
      (dot (0 : Fin 3) 0 0 * dot 2 0 0) := by
  rw [far_trace _ (table_ok.prior true).2]
  exact Reading64.bound readAf100 readBh000 (by decide) (by decide) (by decide)
    sumf100 (by norm_num)

def Af101 := closedStep64 48 true Ah101 raw0 (initial 2)
theorem readAf101 :
    Reading64 true 2 (send (table false) (table false)
      (send (table true) (hit 0 1 (table true)) rho1)) Af101 :=
  go_twice64 tag0 readAh101 (by decide) (by decide +kernel)

theorem sumf101 : price64 48 Af101 Bh001 = 215373652304402619944591028151332599414809350063882 := by decide +kernel

theorem bondf101 :
    (5756430972/10^10) ≤ raw table (fun b => diagonal (probIn b)) true
      (dot (0 : Fin 3) 1 0 * dot 2 1 0) := by
  rw [far_trace _ (table_ok.prior true).2]
  exact Reading64.bound readAf101 readBh001 (by decide) (by decide) (by decide)
    sumf101 (by norm_num)

def Af110 := closedStep64 48 true Ah110 raw0 (initial 2)
theorem readAf110 :
    Reading64 true 2 (send (table false) (table false)
      (send (table true) (hit 1 0 (table true)) rho1)) Af110 :=
  go_twice64 tag0 readAh110 (by decide) (by decide +kernel)

theorem sumf110 : price64 48 Af110 Bh010 = 87924170603526899722519672202868396280830927328410 := by decide +kernel

theorem bondf110 :
    (2350006202/10^10) ≤ raw table (fun b => diagonal (probIn b)) true
      (dot (0 : Fin 3) 0 1 * dot 2 0 1) := by
  rw [far_trace _ (table_ok.prior true).2]
  exact Reading64.bound readAf110 readBh010 (by decide) (by decide) (by decide)
    sumf110 (by norm_num)

def Af111 := closedStep64 48 true Ah111 raw0 (initial 2)
theorem readAf111 :
    Reading64 true 2 (send (table false) (table false)
      (send (table true) (hit 1 1 (table true)) rho1)) Af111 :=
  go_twice64 tag0 readAh111 (by decide) (by decide +kernel)

theorem sumf111 : price64 48 Af111 Bh011 = 87971036752174252194797620090084255399146149995768 := by decide +kernel

theorem bondf111 :
    (2351258824/10^10) ≤ raw table (fun b => diagonal (probIn b)) true
      (dot (0 : Fin 3) 1 1 * dot 2 1 1) := by
  rw [far_trace _ (table_ok.prior true).2]
  exact Reading64.bound readAf111 readBh011 (by decide) (by decide) (by decide)
    sumf111 (by norm_num)

def Af120 := closedStep64 48 true Ah120 raw0 (initial 2)
theorem readAf120 :
    Reading64 true 2 (send (table false) (table false)
      (send (table true) (hit 2 0 (table true)) rho1)) Af120 :=
  go_twice64 tag0 readAh120 (by decide) (by decide +kernel)

theorem sumf120 : price64 48 Af120 Bh020 = 87798998336886853321627187676934568891264711457087 := by decide +kernel

theorem bondf120 :
    (2346660642/10^10) ≤ raw table (fun b => diagonal (probIn b)) true
      (dot (0 : Fin 3) 0 2 * dot 2 0 2) := by
  rw [far_trace _ (table_ok.prior true).2]
  exact Reading64.bound readAf120 readBh020 (by decide) (by decide) (by decide)
    sumf120 (by norm_num)

def Af121 := closedStep64 48 true Ah121 raw0 (initial 2)
theorem readAf121 :
    Reading64 true 2 (send (table false) (table false)
      (send (table true) (hit 2 1 (table true)) rho1)) Af121 :=
  go_twice64 tag0 readAh121 (by decide) (by decide +kernel)

theorem sumf121 : price64 48 Af121 Bh021 = 87867657432378375472031703997239097524278362012508 := by decide +kernel

theorem bondf121 :
    (2348495738/10^10) ≤ raw table (fun b => diagonal (probIn b)) true
      (dot (0 : Fin 3) 1 2 * dot 2 1 2) := by
  rw [far_trace _ (table_ok.prior true).2]
  exact Reading64.bound readAf121 readBh021 (by decide) (by decide) (by decide)
    sumf121 (by norm_num)

end SquareBand.Input.Ridge
