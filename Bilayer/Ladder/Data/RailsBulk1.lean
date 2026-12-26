module

public import Bilayer.Ladder.Transit
public import Bilayer.Ladder.Data.RailsLabels

@[expose] public section
noncomputable section

open Matrix SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Strip.Test
open scoped Kronecker

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option exponentiation.threshold 1048576

namespace SquareBand.Input.Rails

open SquareBand.Film SquareBand.Strip.Transfer Bilayer.Ladder

def Av100 := closedStep 32 true inlet1 raw1 (toggle 0 0 (toggle 0 1 (initial 2)))
theorem readAv100 : Reading true 1 (send (table true) (hit 0 0 (hit 0 1 (table true))) rho1) Av100 :=
  go_in tag1 ((tag1.hit 0 1).hit 0 0) enter1 (by decide) (by decide +kernel)

theorem sumv100 : price 32 Av100 exitRows = 226627958697476442003658819476618916280604135784448 := by decide +kernel

theorem bondv100 :
    (6057232102/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 1) 0 0 * dot 0 1 0) := by
  rw [across_trace _ (table_ok.prior true).2]
  exact Reading.bound readAv100 exitOk.read (by decide) (by decide) (by decide) sumv100 (by norm_num)

def Ah100 := closedStep 32 true inlet1 raw1 (toggle 0 0 (initial 2))
theorem readAh100 : Reading true 1 (send (table true) (hit 0 0 (table true)) rho1) Ah100 :=
  go_in tag1 (tag1.hit 0 0) enter1 (by decide) (by decide +kernel)

def Bh100 := closedStep 32 false exitRows raw0 (toggle 0 0 (initial 2))
theorem readBh100 : Reading false 1 (receive (table false) (hit 0 0 (table false)) 1) Bh100 :=
  go_out tag0 (tag0.hit 0 0) exitOk (by decide) (by decide +kernel)

theorem sumh100 : price 32 Ah100 Bh100 = 207226595810124590120987709813045162674921291724419 := by decide +kernel

theorem bondh100 :
    (5538679321/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 2) 0 0 * dot 1 0 0) := by
  rw [along_trace _ (table_ok.prior true).2]
  exact Reading.bound readAh100 readBh100 (by decide) (by decide) (by decide) sumh100 (by norm_num)

def Ah101 := closedStep 32 true inlet1 raw1 (toggle 0 1 (initial 2))
theorem readAh101 : Reading true 1 (send (table true) (hit 0 1 (table true)) rho1) Ah101 :=
  go_in tag1 (tag1.hit 0 1) enter1 (by decide) (by decide +kernel)

def Bh101 := closedStep 32 false exitRows raw0 (toggle 0 1 (initial 2))
theorem readBh101 : Reading false 1 (receive (table false) (hit 0 1 (table false)) 1) Bh101 :=
  go_out tag0 (tag0.hit 0 1) exitOk (by decide) (by decide +kernel)

theorem sumh101 : price 32 Ah101 Bh101 = 207428397705531249551836227813651707627467060590201 := by decide +kernel

theorem bondh101 :
    (5544073011/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 2) 1 0 * dot 1 1 0) := by
  rw [along_trace _ (table_ok.prior true).2]
  exact Reading.bound readAh101 readBh101 (by decide) (by decide) (by decide) sumh101 (by norm_num)

def Av110 := closedStep 32 true inlet1 raw1 (toggle 1 0 (toggle 1 1 (initial 2)))
theorem readAv110 : Reading true 1 (send (table true) (hit 1 0 (hit 1 1 (table true))) rho1) Av110 :=
  go_in tag1 ((tag1.hit 1 1).hit 1 0) enter1 (by decide) (by decide +kernel)

theorem sumv110 : price 32 Av110 exitRows = 90320404362497660866914651944931118314048593068032 := by decide +kernel

theorem bondv110 :
    (2414051892/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 1) 0 1 * dot 0 1 1) := by
  rw [across_trace _ (table_ok.prior true).2]
  exact Reading.bound readAv110 exitOk.read (by decide) (by decide) (by decide) sumv110 (by norm_num)

def Ah110 := closedStep 32 true inlet1 raw1 (toggle 1 0 (initial 2))
theorem readAh110 : Reading true 1 (send (table true) (hit 1 0 (table true)) rho1) Ah110 :=
  go_in tag1 (tag1.hit 1 0) enter1 (by decide) (by decide +kernel)

def Bh110 := closedStep 32 false exitRows raw0 (toggle 1 0 (initial 2))
theorem readBh110 : Reading false 1 (receive (table false) (hit 1 0 (table false)) 1) Bh110 :=
  go_out tag0 (tag0.hit 1 0) exitOk (by decide) (by decide +kernel)

theorem sumh110 : price 32 Ah110 Bh110 = 51155341101638221616389180737806302409395264324189 := by decide +kernel

theorem bondh110 :
    (1367261903/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 2) 0 1 * dot 1 0 1) := by
  rw [along_trace _ (table_ok.prior true).2]
  exact Reading.bound readAh110 readBh110 (by decide) (by decide) (by decide) sumh110 (by norm_num)

def Ah111 := closedStep 32 true inlet1 raw1 (toggle 1 1 (initial 2))
theorem readAh111 : Reading true 1 (send (table true) (hit 1 1 (table true)) rho1) Ah111 :=
  go_in tag1 (tag1.hit 1 1) enter1 (by decide) (by decide +kernel)

def Bh111 := closedStep 32 false exitRows raw0 (toggle 1 1 (initial 2))
theorem readBh111 : Reading false 1 (receive (table false) (hit 1 1 (table false)) 1) Bh111 :=
  go_out tag0 (tag0.hit 1 1) exitOk (by decide) (by decide +kernel)

theorem sumh111 : price 32 Ah111 Bh111 = 51001948997381724069226828676647624130970552260622 := by decide +kernel

theorem bondh111 :
    (1363162093/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 2) 1 1 * dot 1 1 1) := by
  rw [along_trace _ (table_ok.prior true).2]
  exact Reading.bound readAh111 readBh111 (by decide) (by decide) (by decide) sumh111 (by norm_num)

def Av120 := closedStep 32 true inlet1 raw1 (toggle 2 0 (toggle 2 1 (initial 2)))
theorem readAv120 : Reading true 1 (send (table true) (hit 2 0 (hit 2 1 (table true))) rho1) Av120 :=
  go_in tag1 ((tag1.hit 2 1).hit 2 0) enter1 (by decide) (by decide +kernel)

theorem sumv120 : price 32 Av120 exitRows = 90059161949883797765984169642900397934565126045696 := by decide +kernel

theorem bondv120 :
    (2407069497/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 1) 0 2 * dot 0 1 2) := by
  rw [across_trace _ (table_ok.prior true).2]
  exact Reading.bound readAv120 exitOk.read (by decide) (by decide) (by decide) sumv120 (by norm_num)

def Ah120 := closedStep 32 true inlet1 raw1 (toggle 2 0 (initial 2))
theorem readAh120 : Reading true 1 (send (table true) (hit 2 0 (table true)) rho1) Ah120 :=
  go_in tag1 (tag1.hit 2 0) enter1 (by decide) (by decide +kernel)

def Bh120 := closedStep 32 false exitRows raw0 (toggle 2 0 (initial 2))
theorem readBh120 : Reading false 1 (receive (table false) (hit 2 0 (table false)) 1) Bh120 :=
  go_out tag0 (tag0.hit 2 0) exitOk (by decide) (by decide +kernel)

theorem sumh120 : price 32 Ah120 Bh120 = -51025524768877662960391350556494444617677628298449 := by decide +kernel

theorem bondh120 :
    (-1363792221/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 2) 0 2 * dot 1 0 2) := by
  rw [along_trace _ (table_ok.prior true).2]
  exact Reading.bound readAh120 readBh120 (by decide) (by decide) (by decide) sumh120 (by norm_num)

def Ah121 := closedStep 32 true inlet1 raw1 (toggle 2 1 (initial 2))
theorem readAh121 : Reading true 1 (send (table true) (hit 2 1 (table true)) rho1) Ah121 :=
  go_in tag1 (tag1.hit 2 1) enter1 (by decide) (by decide +kernel)

def Bh121 := closedStep 32 false exitRows raw0 (toggle 2 1 (initial 2))
theorem readBh121 : Reading false 1 (receive (table false) (hit 2 1 (table false)) 1) Bh121 :=
  go_out tag0 (tag0.hit 2 1) exitOk (by decide) (by decide +kernel)

theorem sumh121 : price 32 Ah121 Bh121 = -50871967121372402977835074342601156267617850534235 := by decide +kernel

theorem bondh121 :
    (-1359687986/10^10) ≤ raw table (fun b => diagonal (probIn b)) true (dot (0 : Fin 2) 1 2 * dot 1 1 2) := by
  rw [along_trace _ (table_ok.prior true).2]
  exact Reading.bound readAh121 readBh121 (by decide) (by decide) (by decide) sumh121 (by norm_num)

end SquareBand.Input.Rails
