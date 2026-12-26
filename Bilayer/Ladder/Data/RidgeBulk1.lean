module

public import Bilayer.Ladder.Transit
public import Bilayer.Ladder.Data.RidgeLabels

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

def Av100 := closedStep64 48 true inlet1 raw1 (toggle 0 0 (toggle 0 1 (initial 2)))
theorem readAv100 : Reading64 true 1 (send (table true) (hit 0 0 (hit 0 1 (table true))) rho1) Av100 :=
  go_in64 tag1 ((tag1.hit 0 1).hit 0 0) enter1 (by decide) (by decide +kernel)

theorem sumv100 : price64 48 Av100 exitRows = 216844584223568246788149136379634348760455326990336 := by decide +kernel

theorem bondv100 :
    (5795745521/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 1) 0 0 * dot 0 1 0) := by
  rw [across_trace _ (table_ok.prior true).2]
  exact Reading64.bound readAv100 exitOk.read (by decide) (by decide) (by decide) sumv100 (by norm_num)

def Ah100 := closedStep64 48 true inlet1 raw1 (toggle 0 0 (initial 2))
theorem readAh100 : Reading64 true 1 (send (table true) (hit 0 0 (table true)) rho1) Ah100 :=
  go_in64 tag1 (tag1.hit 0 0) enter1 (by decide) (by decide +kernel)

def Bh100 := closedStep64 48 false exitRows raw0 (toggle 0 0 (initial 2))
theorem readBh100 : Reading64 false 1 (receive (table false) (hit 0 0 (table false)) 1) Bh100 :=
  go_out64 tag0 (tag0.hit 0 0) exitOk (by decide) (by decide +kernel)

theorem sumh100 : price64 48 Ah100 Bh100 = 198185259625175912653404798545349092727211606162929 := by decide +kernel

theorem bondh100 :
    (5297025678/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 2) 0 0 * dot 1 0 0) := by
  rw [along_trace _ (table_ok.prior true).2]
  exact Reading64.bound readAh100 readBh100 (by decide) (by decide) (by decide) sumh100 (by norm_num)

def Ah101 := closedStep64 48 true inlet1 raw1 (toggle 0 1 (initial 2))
theorem readAh101 : Reading64 true 1 (send (table true) (hit 0 1 (table true)) rho1) Ah101 :=
  go_in64 tag1 (tag1.hit 0 1) enter1 (by decide) (by decide +kernel)

def Bh101 := closedStep64 48 false exitRows raw0 (toggle 0 1 (initial 2))
theorem readBh101 : Reading64 false 1 (receive (table false) (hit 0 1 (table false)) 1) Bh101 :=
  go_out64 tag0 (tag0.hit 0 1) exitOk (by decide) (by decide +kernel)

theorem sumh101 : price64 48 Ah101 Bh101 = 197630182629231247109692503192056942948330076187132 := by decide +kernel

theorem bondh101 :
    (5282189776/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 2) 1 0 * dot 1 1 0) := by
  rw [along_trace _ (table_ok.prior true).2]
  exact Reading64.bound readAh101 readBh101 (by decide) (by decide) (by decide) sumh101 (by norm_num)

def Av110 := closedStep64 48 true inlet1 raw1 (toggle 1 0 (toggle 1 1 (initial 2)))
theorem readAv110 : Reading64 true 1 (send (table true) (hit 1 0 (hit 1 1 (table true))) rho1) Av110 :=
  go_in64 tag1 ((tag1.hit 1 1).hit 1 0) enter1 (by decide) (by decide +kernel)

theorem sumv110 : price64 48 Av110 exitRows = 89929761402174175425714457460974371713267724713984 := by decide +kernel

theorem bondv110 :
    (2403610925/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 1) 0 1 * dot 0 1 1) := by
  rw [across_trace _ (table_ok.prior true).2]
  exact Reading64.bound readAv110 exitOk.read (by decide) (by decide) (by decide) sumv110 (by norm_num)

def Ah110 := closedStep64 48 true inlet1 raw1 (toggle 1 0 (initial 2))
theorem readAh110 : Reading64 true 1 (send (table true) (hit 1 0 (table true)) rho1) Ah110 :=
  go_in64 tag1 (tag1.hit 1 0) enter1 (by decide) (by decide +kernel)

def Bh110 := closedStep64 48 false exitRows raw0 (toggle 1 0 (initial 2))
theorem readBh110 : Reading64 false 1 (receive (table false) (hit 1 0 (table false)) 1) Bh110 :=
  go_out64 tag0 (tag0.hit 1 0) exitOk (by decide) (by decide +kernel)

theorem sumh110 : price64 48 Ah110 Bh110 = 53251743759665116409788922793827378906625627104966 := by decide +kernel

theorem bondh110 :
    (1423293813/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 2) 0 1 * dot 1 0 1) := by
  rw [along_trace _ (table_ok.prior true).2]
  exact Reading64.bound readAh110 readBh110 (by decide) (by decide) (by decide) sumh110 (by norm_num)

def Ah111 := closedStep64 48 true inlet1 raw1 (toggle 1 1 (initial 2))
theorem readAh111 : Reading64 true 1 (send (table true) (hit 1 1 (table true)) rho1) Ah111 :=
  go_in64 tag1 (tag1.hit 1 1) enter1 (by decide) (by decide +kernel)

def Bh111 := closedStep64 48 false exitRows raw0 (toggle 1 1 (initial 2))
theorem readBh111 : Reading64 false 1 (receive (table false) (hit 1 1 (table false)) 1) Bh111 :=
  go_out64 tag0 (tag0.hit 1 1) exitOk (by decide) (by decide +kernel)

theorem sumh111 : price64 48 Ah111 Bh111 = 53181570723430919173702485506111300949563812867827 := by decide +kernel

theorem bondh111 :
    (1421418253/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 2) 1 1 * dot 1 1 1) := by
  rw [along_trace _ (table_ok.prior true).2]
  exact Reading64.bound readAh111 readBh111 (by decide) (by decide) (by decide) sumh111 (by norm_num)

def Av120 := closedStep64 48 true inlet1 raw1 (toggle 2 0 (toggle 2 1 (initial 2)))
theorem readAv120 : Reading64 true 1 (send (table true) (hit 2 0 (hit 2 1 (table true))) rho1) Av120 :=
  go_in64 tag1 ((tag1.hit 2 1).hit 2 0) enter1 (by decide) (by decide +kernel)

theorem sumv120 : price64 48 Av120 exitRows = 89823211919784728123904917646173956164476030943232 := by decide +kernel

theorem bondv120 :
    (2400763108/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 1) 0 2 * dot 0 1 2) := by
  rw [across_trace _ (table_ok.prior true).2]
  exact Reading64.bound readAv120 exitOk.read (by decide) (by decide) (by decide) sumv120 (by norm_num)

def Ah120 := closedStep64 48 true inlet1 raw1 (toggle 2 0 (initial 2))
theorem readAh120 : Reading64 true 1 (send (table true) (hit 2 0 (table true)) rho1) Ah120 :=
  go_in64 tag1 (tag1.hit 2 0) enter1 (by decide) (by decide +kernel)

def Bh120 := closedStep64 48 false exitRows raw0 (toggle 2 0 (initial 2))
theorem readBh120 : Reading64 false 1 (receive (table false) (hit 2 0 (table false)) 1) Bh120 :=
  go_out64 tag0 (tag0.hit 2 0) exitOk (by decide) (by decide +kernel)

theorem sumh120 : price64 48 Ah120 Bh120 = -53135506139908765853799821306904138454893881248471 := by decide +kernel

theorem bondh120 :
    (-1420187058/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 2) 0 2 * dot 1 0 2) := by
  rw [along_trace _ (table_ok.prior true).2]
  exact Reading64.bound readAh120 readBh120 (by decide) (by decide) (by decide) sumh120 (by norm_num)

def Ah121 := closedStep64 48 true inlet1 raw1 (toggle 2 1 (initial 2))
theorem readAh121 : Reading64 true 1 (send (table true) (hit 2 1 (table true)) rho1) Ah121 :=
  go_in64 tag1 (tag1.hit 2 1) enter1 (by decide) (by decide +kernel)

def Bh121 := closedStep64 48 false exitRows raw0 (toggle 2 1 (initial 2))
theorem readBh121 : Reading64 false 1 (receive (table false) (hit 2 1 (table false)) 1) Bh121 :=
  go_out64 tag0 (tag0.hit 2 1) exitOk (by decide) (by decide +kernel)

theorem sumh121 : price64 48 Ah121 Bh121 = -53065661617618648282641280191335807927648230050017 := by decide +kernel

theorem bondh121 :
    (-1418320278/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 2) 1 2 * dot 1 1 2) := by
  rw [along_trace _ (table_ok.prior true).2]
  exact Reading64.bound readAh121 readBh121 (by decide) (by decide) (by decide) sumh121 (by norm_num)

end SquareBand.Input.Ridge
