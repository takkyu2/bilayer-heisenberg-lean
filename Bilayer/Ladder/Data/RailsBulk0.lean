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

def Av000 := closedStep 32 true inlet0 raw0 (toggle 0 0 (toggle 0 1 (initial 2)))
theorem readAv000 : Reading true 1 (send (table false) (hit 0 0 (hit 0 1 (table false))) rho0) Av000 :=
  go_in tag0 ((tag0.hit 0 1).hit 0 0) enter0 (by decide) (by decide +kernel)

theorem sumv000 : price 32 Av000 exitRows = 226629355643708193665484217776000675249496170430464 := by decide +kernel

theorem bondv000 :
    (6057269439/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 1) 0 0 * dot 0 1 0) := by
  rw [across_trace _ (table_ok.prior false).2]
  exact Reading.bound readAv000 exitOk.read (by decide) (by decide) (by decide) sumv000 (by norm_num)

def Ah000 := closedStep 32 true inlet0 raw0 (toggle 0 0 (initial 2))
theorem readAh000 : Reading true 1 (send (table false) (hit 0 0 (table false)) rho0) Ah000 :=
  go_in tag0 (tag0.hit 0 0) enter0 (by decide) (by decide +kernel)

def Bh000 := closedStep 32 false exitRows raw1 (toggle 0 0 (initial 2))
theorem readBh000 : Reading false 1 (receive (table true) (hit 0 0 (table true)) 1) Bh000 :=
  go_out tag1 (tag1.hit 0 0) exitOk (by decide) (by decide +kernel)

theorem sumh000 : price 32 Ah000 Bh000 = 296833749975722261435198013320876731977712316917865 := by decide +kernel

theorem bondh000 :
    (7933667715/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 2) 0 0 * dot 1 0 0) := by
  rw [along_trace _ (table_ok.prior false).2]
  exact Reading.bound readAh000 readBh000 (by decide) (by decide) (by decide) sumh000 (by norm_num)

def Ah001 := closedStep 32 true inlet0 raw0 (toggle 0 1 (initial 2))
theorem readAh001 : Reading true 1 (send (table false) (hit 0 1 (table false)) rho0) Ah001 :=
  go_in tag0 (tag0.hit 0 1) enter0 (by decide) (by decide +kernel)

def Bh001 := closedStep 32 false exitRows raw1 (toggle 0 1 (initial 2))
theorem readBh001 : Reading false 1 (receive (table true) (hit 0 1 (table true)) 1) Bh001 :=
  go_out tag1 (tag1.hit 0 1) exitOk (by decide) (by decide +kernel)

theorem sumh001 : price 32 Ah001 Bh001 = 297230929849169502505690277254510864244417187343261 := by decide +kernel

theorem bondh001 :
    (7944283399/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 2) 1 0 * dot 1 1 0) := by
  rw [along_trace _ (table_ok.prior false).2]
  exact Reading.bound readAh001 readBh001 (by decide) (by decide) (by decide) sumh001 (by norm_num)

def Av010 := closedStep 32 true inlet0 raw0 (toggle 1 0 (toggle 1 1 (initial 2)))
theorem readAv010 : Reading true 1 (send (table false) (hit 1 0 (hit 1 1 (table false))) rho0) Av010 :=
  go_in tag0 ((tag0.hit 1 1).hit 1 0) enter0 (by decide) (by decide +kernel)

theorem sumv010 : price 32 Av010 exitRows = 90173335794311164435776226456991589121406783193088 := by decide +kernel

theorem bondv010 :
    (2410121096/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 1) 0 1 * dot 0 1 1) := by
  rw [across_trace _ (table_ok.prior false).2]
  exact Reading.bound readAv010 exitOk.read (by decide) (by decide) (by decide) sumv010 (by norm_num)

def Ah010 := closedStep 32 true inlet0 raw0 (toggle 1 0 (initial 2))
theorem readAh010 : Reading true 1 (send (table false) (hit 1 0 (table false)) rho0) Ah010 :=
  go_in tag0 (tag0.hit 1 0) enter0 (by decide) (by decide +kernel)

def Bh010 := closedStep 32 false exitRows raw1 (toggle 1 0 (initial 2))
theorem readBh010 : Reading false 1 (receive (table true) (hit 1 0 (table true)) 1) Bh010 :=
  go_out tag1 (tag1.hit 1 0) exitOk (by decide) (by decide +kernel)

theorem sumh010 : price 32 Ah010 Bh010 = 185749069531753482063315416992226375758539791960061 := by decide +kernel

theorem bondh010 :
    (4964635578/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 2) 0 1 * dot 1 0 1) := by
  rw [along_trace _ (table_ok.prior false).2]
  exact Reading.bound readAh010 readBh010 (by decide) (by decide) (by decide) sumh010 (by norm_num)

def Ah011 := closedStep 32 true inlet0 raw0 (toggle 1 1 (initial 2))
theorem readAh011 : Reading true 1 (send (table false) (hit 1 1 (table false)) rho0) Ah011 :=
  go_in tag0 (tag0.hit 1 1) enter0 (by decide) (by decide +kernel)

def Bh011 := closedStep 32 false exitRows raw1 (toggle 1 1 (initial 2))
theorem readBh011 : Reading false 1 (receive (table true) (hit 1 1 (table true)) 1) Bh011 :=
  go_out tag1 (tag1.hit 1 1) exitOk (by decide) (by decide +kernel)

theorem sumh011 : price 32 Ah011 Bh011 = 186023576414749020951149685017404448714043217075260 := by decide +kernel

theorem bondh011 :
    (4971972501/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 2) 1 1 * dot 1 1 1) := by
  rw [along_trace _ (table_ok.prior false).2]
  exact Reading.bound readAh011 readBh011 (by decide) (by decide) (by decide) sumh011 (by norm_num)

def Av020 := closedStep 32 true inlet0 raw0 (toggle 2 0 (toggle 2 1 (initial 2)))
theorem readAv020 : Reading true 1 (send (table false) (hit 2 0 (hit 2 1 (table false))) rho0) Av020 :=
  go_in tag0 ((tag0.hit 2 1).hit 2 0) enter0 (by decide) (by decide +kernel)

theorem sumv020 : price 32 Av020 exitRows = 90208079354196073488125433596049401943672857034752 := by decide +kernel

theorem bondv020 :
    (2411049709/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 1) 0 2 * dot 0 1 2) := by
  rw [across_trace _ (table_ok.prior false).2]
  exact Reading.bound readAv020 exitOk.read (by decide) (by decide) (by decide) sumv020 (by norm_num)

def Ah020 := closedStep 32 true inlet0 raw0 (toggle 2 0 (initial 2))
theorem readAh020 : Reading true 1 (send (table false) (hit 2 0 (table false)) rho0) Ah020 :=
  go_in tag0 (tag0.hit 2 0) enter0 (by decide) (by decide +kernel)

def Bh020 := closedStep 32 false exitRows raw1 (toggle 2 0 (initial 2))
theorem readBh020 : Reading false 1 (receive (table true) (hit 2 0 (table true)) 1) Bh020 :=
  go_out tag1 (tag1.hit 2 0) exitOk (by decide) (by decide +kernel)

theorem sumh020 : price 32 Ah020 Bh020 = 185657341882946349602115631662492714774601049865355 := by decide +kernel

theorem bondh020 :
    (4962183914/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 2) 0 2 * dot 1 0 2) := by
  rw [along_trace _ (table_ok.prior false).2]
  exact Reading.bound readAh020 readBh020 (by decide) (by decide) (by decide) sumh020 (by norm_num)

def Ah021 := closedStep 32 true inlet0 raw0 (toggle 2 1 (initial 2))
theorem readAh021 : Reading true 1 (send (table false) (hit 2 1 (table false)) rho0) Ah021 :=
  go_in tag0 (tag0.hit 2 1) enter0 (by decide) (by decide +kernel)

def Bh021 := closedStep 32 false exitRows raw1 (toggle 2 1 (initial 2))
theorem readBh021 : Reading false 1 (receive (table true) (hit 2 1 (table true)) 1) Bh021 :=
  go_out tag1 (tag1.hit 2 1) exitOk (by decide) (by decide +kernel)

theorem sumh021 : price 32 Ah021 Bh021 = 185931004002457263357671164008834162530743099271663 := by decide +kernel

theorem bondh021 :
    (4969498259/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 2) 1 2 * dot 1 1 2) := by
  rw [along_trace _ (table_ok.prior false).2]
  exact Reading.bound readAh021 readBh021 (by decide) (by decide) (by decide) sumh021 (by norm_num)

end SquareBand.Input.Rails
