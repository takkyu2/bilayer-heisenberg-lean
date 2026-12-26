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

def Av000 := closedStep64 48 true inlet0 raw0 (toggle 0 0 (toggle 0 1 (initial 2)))
theorem readAv000 : Reading64 true 1 (send (table false) (hit 0 0 (hit 0 1 (table false))) rho0) Av000 :=
  go_in64 tag0 ((tag0.hit 0 1).hit 0 0) enter0 (by decide) (by decide +kernel)

theorem sumv000 : price64 48 Av000 exitRows = 216844578168015763017186707392770196397881563283456 := by decide +kernel

theorem bondv000 :
    (5795745360/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 1) 0 0 * dot 0 1 0) := by
  rw [across_trace _ (table_ok.prior false).2]
  exact Reading64.bound readAv000 exitOk.read (by decide) (by decide) (by decide) sumv000 (by norm_num)

def Ah000 := closedStep64 48 true inlet0 raw0 (toggle 0 0 (initial 2))
theorem readAh000 : Reading64 true 1 (send (table false) (hit 0 0 (table false)) rho0) Ah000 :=
  go_in64 tag0 (tag0.hit 0 0) enter0 (by decide) (by decide +kernel)

def Bh000 := closedStep64 48 false exitRows raw1 (toggle 0 0 (initial 2))
theorem readBh000 : Reading64 false 1 (receive (table true) (hit 0 0 (table true)) 1) Bh000 :=
  go_out64 tag1 (tag1.hit 0 0) exitOk (by decide) (by decide +kernel)

theorem sumh000 : price64 48 Ah000 Bh000 = 297876365082169495922304703689293864009500141742696 := by decide +kernel

theorem bondh000 :
    (7961534364/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 2) 0 0 * dot 1 0 0) := by
  rw [along_trace _ (table_ok.prior false).2]
  exact Reading64.bound readAh000 readBh000 (by decide) (by decide) (by decide) sumh000 (by norm_num)

def Ah001 := closedStep64 48 true inlet0 raw0 (toggle 0 1 (initial 2))
theorem readAh001 : Reading64 true 1 (send (table false) (hit 0 1 (table false)) rho0) Ah001 :=
  go_in64 tag0 (tag0.hit 0 1) enter0 (by decide) (by decide +kernel)

def Bh001 := closedStep64 48 false exitRows raw1 (toggle 0 1 (initial 2))
theorem readBh001 : Reading64 false 1 (receive (table true) (hit 0 1 (table true)) 1) Bh001 :=
  go_out64 tag1 (tag1.hit 0 1) exitOk (by decide) (by decide +kernel)

theorem sumh001 : price64 48 Ah001 Bh001 = 297868020798836551998812656369354402673515381584529 := by decide +kernel

theorem bondh001 :
    (7961311341/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 2) 1 0 * dot 1 1 0) := by
  rw [along_trace _ (table_ok.prior false).2]
  exact Reading64.bound readAh001 readBh001 (by decide) (by decide) (by decide) sumh001 (by norm_num)

def Av010 := closedStep64 48 true inlet0 raw0 (toggle 1 0 (toggle 1 1 (initial 2)))
theorem readAv010 : Reading64 true 1 (send (table false) (hit 1 0 (hit 1 1 (table false))) rho0) Av010 :=
  go_in64 tag0 ((tag0.hit 1 1).hit 1 0) enter0 (by decide) (by decide +kernel)

theorem sumv010 : price64 48 Av010 exitRows = 89925048287811323729430148169674849285683386777600 := by decide +kernel

theorem bondv010 :
    (2403484955/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 1) 0 1 * dot 0 1 1) := by
  rw [across_trace _ (table_ok.prior false).2]
  exact Reading64.bound readAv010 exitOk.read (by decide) (by decide) (by decide) sumv010 (by norm_num)

def Ah010 := closedStep64 48 true inlet0 raw0 (toggle 1 0 (initial 2))
theorem readAh010 : Reading64 true 1 (send (table false) (hit 1 0 (table false)) rho0) Ah010 :=
  go_in64 tag0 (tag0.hit 1 0) enter0 (by decide) (by decide +kernel)

def Bh010 := closedStep64 48 false exitRows raw1 (toggle 1 0 (initial 2))
theorem readBh010 : Reading64 false 1 (receive (table true) (hit 1 0 (table true)) 1) Bh010 :=
  go_out64 tag1 (tag1.hit 1 0) exitOk (by decide) (by decide +kernel)

theorem sumh010 : price64 48 Ah010 Bh010 = 196144350771805068768977905909843500074124935948365 := by decide +kernel

theorem bondh010 :
    (5242476987/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 2) 0 1 * dot 1 0 1) := by
  rw [along_trace _ (table_ok.prior false).2]
  exact Reading64.bound readAh010 readBh010 (by decide) (by decide) (by decide) sumh010 (by norm_num)

def Ah011 := closedStep64 48 true inlet0 raw0 (toggle 1 1 (initial 2))
theorem readAh011 : Reading64 true 1 (send (table false) (hit 1 1 (table false)) rho0) Ah011 :=
  go_in64 tag0 (tag0.hit 1 1) enter0 (by decide) (by decide +kernel)

def Bh011 := closedStep64 48 false exitRows raw1 (toggle 1 1 (initial 2))
theorem readBh011 : Reading64 false 1 (receive (table true) (hit 1 1 (table true)) 1) Bh011 :=
  go_out64 tag1 (tag1.hit 1 1) exitOk (by decide) (by decide +kernel)

theorem sumh011 : price64 48 Ah011 Bh011 = 196711910646302851210719096659235661017534284533118 := by decide +kernel

theorem bondh011 :
    (5257646527/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 2) 1 1 * dot 1 1 1) := by
  rw [along_trace _ (table_ok.prior false).2]
  exact Reading64.bound readAh011 readBh011 (by decide) (by decide) (by decide) sumh011 (by norm_num)

def Av020 := closedStep64 48 true inlet0 raw0 (toggle 2 0 (toggle 2 1 (initial 2)))
theorem readAv020 : Reading64 true 1 (send (table false) (hit 2 0 (hit 2 1 (table false))) rho0) Av020 :=
  go_in64 tag0 ((tag0.hit 2 1).hit 2 0) enter0 (by decide) (by decide +kernel)

theorem sumv020 : price64 48 Av020 exitRows = 89827926355381956789150961433108394929386541809664 := by decide +kernel

theorem bondv020 :
    (2400889114/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 1) 0 2 * dot 0 1 2) := by
  rw [across_trace _ (table_ok.prior false).2]
  exact Reading64.bound readAv020 exitOk.read (by decide) (by decide) (by decide) sumv020 (by norm_num)

def Ah020 := closedStep64 48 true inlet0 raw0 (toggle 2 0 (initial 2))
theorem readAh020 : Reading64 true 1 (send (table false) (hit 2 0 (table false)) rho0) Ah020 :=
  go_in64 tag0 (tag0.hit 2 0) enter0 (by decide) (by decide +kernel)

def Bh020 := closedStep64 48 false exitRows raw1 (toggle 2 0 (initial 2))
theorem readBh020 : Reading64 false 1 (receive (table true) (hit 2 0 (table true)) 1) Bh020 :=
  go_out64 tag1 (tag1.hit 2 0) exitOk (by decide) (by decide +kernel)

theorem sumh020 : price64 48 Ah020 Bh020 = 196062690904477666060779385171010864170670331491742 := by decide +kernel

theorem bondh020 :
    (5240294411/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 2) 0 2 * dot 1 0 2) := by
  rw [along_trace _ (table_ok.prior false).2]
  exact Reading64.bound readAh020 readBh020 (by decide) (by decide) (by decide) sumh020 (by norm_num)

def Ah021 := closedStep64 48 true inlet0 raw0 (toggle 2 1 (initial 2))
theorem readAh021 : Reading64 true 1 (send (table false) (hit 2 1 (table false)) rho0) Ah021 :=
  go_in64 tag0 (tag0.hit 2 1) enter0 (by decide) (by decide +kernel)

def Bh021 := closedStep64 48 false exitRows raw1 (toggle 2 1 (initial 2))
theorem readBh021 : Reading64 false 1 (receive (table true) (hit 2 1 (table true)) 1) Bh021 :=
  go_out64 tag1 (tag1.hit 2 1) exitOk (by decide) (by decide +kernel)

theorem sumh021 : price64 48 Ah021 Bh021 = 196630739135256289889144603245130022800976880847545 := by decide +kernel

theorem bondh021 :
    (5255477003/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 2) 1 2 * dot 1 1 2) := by
  rw [along_trace _ (table_ok.prior false).2]
  exact Reading64.bound readAh021 readBh021 (by decide) (by decide) (by decide) sumh021 (by norm_num)

end SquareBand.Input.Ridge
