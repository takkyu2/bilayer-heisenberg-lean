module

public import Bilayer.Ladder.Transit
public import Bilayer.Ladder.Data.SpurLabels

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

def Av100 := closedStep 32 true inlet1 raw1 (toggle 0 0 (toggle 0 1 (initial 2)))
theorem readAv100 : Reading true 1 (send (table true) (hit 0 0 (hit 0 1 (table true))) rho1) Av100 :=
  go_in tag1 ((tag1.hit 0 1).hit 0 0) enter1 (by decide) (by decide +kernel)

theorem sumv100 : price 32 Av100 exitRows = 223991761227082430696746574447241425268878205779968 := by decide +kernel

theorem bondv100 :
    (5986772746/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 1) 0 0 * dot 0 1 0) := by
  rw [across_trace _ (table_ok.prior true).2]
  exact Reading.bound readAv100 exitOk.read (by decide) (by decide) (by decide) sumv100 (by norm_num)

def Ah100 := closedStep 32 true inlet1 raw1 (toggle 0 0 (initial 2))
theorem readAh100 : Reading true 1 (send (table true) (hit 0 0 (table true)) rho1) Ah100 :=
  go_in tag1 (tag1.hit 0 0) enter1 (by decide) (by decide +kernel)

def Bh100 := closedStep 32 false exitRows raw0 (toggle 0 0 (initial 2))
theorem readBh100 : Reading false 1 (receive (table false) (hit 0 0 (table false)) 1) Bh100 :=
  go_out tag0 (tag0.hit 0 0) exitOk (by decide) (by decide +kernel)

theorem sumh100 : price 32 Ah100 Bh100 = 204903755731146412691642463192810122705141605958807 := by decide +kernel

theorem bondh100 :
    (5476595271/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 2) 0 0 * dot 1 0 0) := by
  rw [along_trace _ (table_ok.prior true).2]
  exact Reading.bound readAh100 readBh100 (by decide) (by decide) (by decide) sumh100 (by norm_num)

def Ah101 := closedStep 32 true inlet1 raw1 (toggle 0 1 (initial 2))
theorem readAh101 : Reading true 1 (send (table true) (hit 0 1 (table true)) rho1) Ah101 :=
  go_in tag1 (tag1.hit 0 1) enter1 (by decide) (by decide +kernel)

def Bh101 := closedStep 32 false exitRows raw0 (toggle 0 1 (initial 2))
theorem readBh101 : Reading false 1 (receive (table false) (hit 0 1 (table false)) 1) Bh101 :=
  go_out tag0 (tag0.hit 0 1) exitOk (by decide) (by decide +kernel)

theorem sumh101 : price 32 Ah101 Bh101 = 204530772064093791829058413253774969166971832100568 := by decide +kernel

theorem bondh101 :
    (5466626296/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 2) 1 0 * dot 1 1 0) := by
  rw [along_trace _ (table_ok.prior true).2]
  exact Reading.bound readAh101 readBh101 (by decide) (by decide) (by decide) sumh101 (by norm_num)

def Av110 := closedStep 32 true inlet1 raw1 (toggle 1 0 (toggle 1 1 (initial 2)))
theorem readAv110 : Reading true 1 (send (table true) (hit 1 0 (hit 1 1 (table true))) rho1) Av110 :=
  go_in tag1 ((tag1.hit 1 1).hit 1 0) enter1 (by decide) (by decide +kernel)

theorem sumv110 : price 32 Av110 exitRows = 90399057278297827039700850442249929777299576586240 := by decide +kernel

theorem bondv110 :
    (2416154100/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 1) 0 1 * dot 0 1 1) := by
  rw [across_trace _ (table_ok.prior true).2]
  exact Reading.bound readAv110 exitOk.read (by decide) (by decide) (by decide) sumv110 (by norm_num)

def Ah110 := closedStep 32 true inlet1 raw1 (toggle 1 0 (initial 2))
theorem readAh110 : Reading true 1 (send (table true) (hit 1 0 (table true)) rho1) Ah110 :=
  go_in tag1 (tag1.hit 1 0) enter1 (by decide) (by decide +kernel)

def Bh110 := closedStep 32 false exitRows raw0 (toggle 1 0 (initial 2))
theorem readBh110 : Reading false 1 (receive (table false) (hit 1 0 (table false)) 1) Bh110 :=
  go_out tag0 (tag0.hit 1 0) exitOk (by decide) (by decide +kernel)

theorem sumh110 : price 32 Ah110 Bh110 = 51757194312519312844400530719974182424459871744855 := by decide +kernel

theorem bondh110 :
    (1383348023/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 2) 0 1 * dot 1 0 1) := by
  rw [along_trace _ (table_ok.prior true).2]
  exact Reading.bound readAh110 readBh110 (by decide) (by decide) (by decide) sumh110 (by norm_num)

def Ah111 := closedStep 32 true inlet1 raw1 (toggle 1 1 (initial 2))
theorem readAh111 : Reading true 1 (send (table true) (hit 1 1 (table true)) rho1) Ah111 :=
  go_in tag1 (tag1.hit 1 1) enter1 (by decide) (by decide +kernel)

def Bh111 := closedStep 32 false exitRows raw0 (toggle 1 1 (initial 2))
theorem readBh111 : Reading false 1 (receive (table false) (hit 1 1 (table false)) 1) Bh111 :=
  go_out tag0 (tag0.hit 1 1) exitOk (by decide) (by decide +kernel)

theorem sumh111 : price 32 Ah111 Bh111 = 51680661686574824868274904536963590320123027771906 := by decide +kernel

theorem bondh111 :
    (1381302486/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 2) 1 1 * dot 1 1 1) := by
  rw [along_trace _ (table_ok.prior true).2]
  exact Reading.bound readAh111 readBh111 (by decide) (by decide) (by decide) sumh111 (by norm_num)

def Av120 := closedStep 32 true inlet1 raw1 (toggle 2 0 (toggle 2 1 (initial 2)))
theorem readAv120 : Reading true 1 (send (table true) (hit 2 0 (hit 2 1 (table true))) rho1) Av120 :=
  go_in tag1 ((tag1.hit 2 1).hit 2 0) enter1 (by decide) (by decide +kernel)

theorem sumv120 : price 32 Av120 exitRows = 90168764339778148670700037836145248003871519801344 := by decide +kernel

theorem bondv120 :
    (2409998911/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 1) 0 2 * dot 0 1 2) := by
  rw [across_trace _ (table_ok.prior true).2]
  exact Reading.bound readAv120 exitOk.read (by decide) (by decide) (by decide) sumv120 (by norm_num)

def Ah120 := closedStep 32 true inlet1 raw1 (toggle 2 0 (initial 2))
theorem readAh120 : Reading true 1 (send (table true) (hit 2 0 (table true)) rho1) Ah120 :=
  go_in tag1 (tag1.hit 2 0) enter1 (by decide) (by decide +kernel)

def Bh120 := closedStep 32 false exitRows raw0 (toggle 2 0 (initial 2))
theorem readBh120 : Reading false 1 (receive (table false) (hit 2 0 (table false)) 1) Bh120 :=
  go_out tag0 (tag0.hit 2 0) exitOk (by decide) (by decide +kernel)

theorem sumh120 : price 32 Ah120 Bh120 = -51632188270538929456596543208640902643272706180879 := by decide +kernel

theorem bondh120 :
    (-1380006909/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 2) 0 2 * dot 1 0 2) := by
  rw [along_trace _ (table_ok.prior true).2]
  exact Reading.bound readAh120 readBh120 (by decide) (by decide) (by decide) sumh120 (by norm_num)

def Ah121 := closedStep 32 true inlet1 raw1 (toggle 2 1 (initial 2))
theorem readAh121 : Reading true 1 (send (table true) (hit 2 1 (table true)) rho1) Ah121 :=
  go_in tag1 (tag1.hit 2 1) enter1 (by decide) (by decide +kernel)

def Bh121 := closedStep 32 false exitRows raw0 (toggle 2 1 (initial 2))
theorem readBh121 : Reading false 1 (receive (table false) (hit 2 1 (table false)) 1) Bh121 :=
  go_out tag0 (tag0.hit 2 1) exitOk (by decide) (by decide +kernel)

theorem sumh121 : price 32 Ah121 Bh121 = -51556690013992056195171454712112825998264077084530 := by decide +kernel

theorem bondh121 :
    (-1377989018/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 2) 1 2 * dot 1 1 2) := by
  rw [along_trace _ (table_ok.prior true).2]
  exact Reading.bound readAh121 readBh121 (by decide) (by decide) (by decide) sumh121 (by norm_num)

end SquareBand.Input.Spur
