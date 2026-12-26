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

def Av000 := closedStep 32 true inlet0 raw0 (toggle 0 0 (toggle 0 1 (initial 2)))
theorem readAv000 : Reading true 1 (send (table false) (hit 0 0 (hit 0 1 (table false))) rho0) Av000 :=
  go_in tag0 ((tag0.hit 0 1).hit 0 0) enter0 (by decide) (by decide +kernel)

theorem sumv000 : price 32 Av000 exitRows = 223994886825768016022691184009731726016980000440320 := by decide +kernel

theorem bondv000 :
    (5986856286/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 1) 0 0 * dot 0 1 0) := by
  rw [across_trace _ (table_ok.prior false).2]
  exact Reading.bound readAv000 exitOk.read (by decide) (by decide) (by decide) sumv000 (by norm_num)

def Ah000 := closedStep 32 true inlet0 raw0 (toggle 0 0 (initial 2))
theorem readAh000 : Reading true 1 (send (table false) (hit 0 0 (table false)) rho0) Ah000 :=
  go_in tag0 (tag0.hit 0 0) enter0 (by decide) (by decide +kernel)

def Bh000 := closedStep 32 false exitRows raw1 (toggle 0 0 (initial 2))
theorem readBh000 : Reading false 1 (receive (table true) (hit 0 0 (table true)) 1) Bh000 :=
  go_out tag1 (tag1.hit 0 0) exitOk (by decide) (by decide +kernel)

theorem sumh000 : price 32 Ah000 Bh000 = 296947639506300353946850155273215396595589268356602 := by decide +kernel

theorem bondh000 :
    (7936711715/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 2) 0 0 * dot 1 0 0) := by
  rw [along_trace _ (table_ok.prior false).2]
  exact Reading.bound readAh000 readBh000 (by decide) (by decide) (by decide) sumh000 (by norm_num)

def Ah001 := closedStep 32 true inlet0 raw0 (toggle 0 1 (initial 2))
theorem readAh001 : Reading true 1 (send (table false) (hit 0 1 (table false)) rho0) Ah001 :=
  go_in tag0 (tag0.hit 0 1) enter0 (by decide) (by decide +kernel)

def Bh001 := closedStep 32 false exitRows raw1 (toggle 0 1 (initial 2))
theorem readBh001 : Reading false 1 (receive (table true) (hit 0 1 (table true)) 1) Bh001 :=
  go_out tag1 (tag1.hit 0 1) exitOk (by decide) (by decide +kernel)

theorem sumh001 : price 32 Ah001 Bh001 = 297217308837340748226011073811066773068429864858655 := by decide +kernel

theorem bondh001 :
    (7943919341/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 2) 1 0 * dot 1 1 0) := by
  rw [along_trace _ (table_ok.prior false).2]
  exact Reading.bound readAh001 readBh001 (by decide) (by decide) (by decide) sumh001 (by norm_num)

def Av010 := closedStep 32 true inlet0 raw0 (toggle 1 0 (toggle 1 1 (initial 2)))
theorem readAv010 : Reading true 1 (send (table false) (hit 1 0 (hit 1 1 (table false))) rho0) Av010 :=
  go_in tag0 ((tag0.hit 1 1).hit 1 0) enter0 (by decide) (by decide +kernel)

theorem sumv010 : price 32 Av010 exitRows = 90278428663383259951300119852065500428707670523904 := by decide +kernel

theorem bondv010 :
    (2412929981/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 1) 0 1 * dot 0 1 1) := by
  rw [across_trace _ (table_ok.prior false).2]
  exact Reading.bound readAv010 exitOk.read (by decide) (by decide) (by decide) sumv010 (by norm_num)

def Ah010 := closedStep 32 true inlet0 raw0 (toggle 1 0 (initial 2))
theorem readAh010 : Reading true 1 (send (table false) (hit 1 0 (table false)) rho0) Ah010 :=
  go_in tag0 (tag0.hit 1 0) enter0 (by decide) (by decide +kernel)

def Bh010 := closedStep 32 false exitRows raw1 (toggle 1 0 (initial 2))
theorem readBh010 : Reading false 1 (receive (table true) (hit 1 0 (table true)) 1) Bh010 :=
  go_out tag1 (tag1.hit 1 0) exitOk (by decide) (by decide +kernel)

theorem sumh010 : price 32 Ah010 Bh010 = 188323062674130321245660806003423953162746380520177 := by decide +kernel

theorem bondh010 :
    (5033432359/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 2) 0 1 * dot 1 0 1) := by
  rw [along_trace _ (table_ok.prior false).2]
  exact Reading.bound readAh010 readBh010 (by decide) (by decide) (by decide) sumh010 (by norm_num)

def Ah011 := closedStep 32 true inlet0 raw0 (toggle 1 1 (initial 2))
theorem readAh011 : Reading true 1 (send (table false) (hit 1 1 (table false)) rho0) Ah011 :=
  go_in tag0 (tag0.hit 1 1) enter0 (by decide) (by decide +kernel)

def Bh011 := closedStep 32 false exitRows raw1 (toggle 1 1 (initial 2))
theorem readBh011 : Reading false 1 (receive (table true) (hit 1 1 (table true)) 1) Bh011 :=
  go_out tag1 (tag1.hit 1 1) exitOk (by decide) (by decide +kernel)

theorem sumh011 : price 32 Ah011 Bh011 = 189023877186612357389586775084559172110377626839962 := by decide +kernel

theorem bondh011 :
    (5052163482/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 2) 1 1 * dot 1 1 1) := by
  rw [along_trace _ (table_ok.prior false).2]
  exact Reading.bound readAh011 readBh011 (by decide) (by decide) (by decide) sumh011 (by norm_num)

def Av020 := closedStep 32 true inlet0 raw0 (toggle 2 0 (toggle 2 1 (initial 2)))
theorem readAv020 : Reading true 1 (send (table false) (hit 2 0 (hit 2 1 (table false))) rho0) Av020 :=
  go_in tag0 ((tag0.hit 2 1).hit 2 0) enter0 (by decide) (by decide +kernel)

theorem sumv020 : price 32 Av020 exitRows = 90290925956728779780360055846510050956685917290496 := by decide +kernel

theorem bondv020 :
    (2413264004/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 1) 0 2 * dot 0 1 2) := by
  rw [across_trace _ (table_ok.prior false).2]
  exact Reading.bound readAv020 exitOk.read (by decide) (by decide) (by decide) sumv020 (by norm_num)

def Ah020 := closedStep 32 true inlet0 raw0 (toggle 2 0 (initial 2))
theorem readAh020 : Reading true 1 (send (table false) (hit 2 0 (table false)) rho0) Ah020 :=
  go_in tag0 (tag0.hit 2 0) enter0 (by decide) (by decide +kernel)

def Bh020 := closedStep 32 false exitRows raw1 (toggle 2 0 (initial 2))
theorem readBh020 : Reading false 1 (receive (table true) (hit 2 0 (table true)) 1) Bh020 :=
  go_out tag1 (tag1.hit 2 0) exitOk (by decide) (by decide +kernel)

theorem sumh020 : price 32 Ah020 Bh020 = 188235858604777072617964010666547548130875607715776 := by decide +kernel

theorem bondh020 :
    (5031101599/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 2) 0 2 * dot 1 0 2) := by
  rw [along_trace _ (table_ok.prior false).2]
  exact Reading.bound readAh020 readBh020 (by decide) (by decide) (by decide) sumh020 (by norm_num)

def Ah021 := closedStep 32 true inlet0 raw0 (toggle 2 1 (initial 2))
theorem readAh021 : Reading true 1 (send (table false) (hit 2 1 (table false)) rho0) Ah021 :=
  go_in tag0 (tag0.hit 2 1) enter0 (by decide) (by decide +kernel)

def Bh021 := closedStep 32 false exitRows raw1 (toggle 2 1 (initial 2))
theorem readBh021 : Reading false 1 (receive (table true) (hit 2 1 (table true)) 1) Bh021 :=
  go_out tag1 (tag1.hit 2 1) exitOk (by decide) (by decide +kernel)

theorem sumh021 : price 32 Ah021 Bh021 = 188937518282971415794697714358831902054544527946453 := by decide +kernel

theorem bondh021 :
    (5049855311/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 2) 1 2 * dot 1 1 2) := by
  rw [along_trace _ (table_ok.prior false).2]
  exact Reading.bound readAh021 readBh021 (by decide) (by decide) (by decide) sumh021 (by norm_num)

end SquareBand.Input.Spur
