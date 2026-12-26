module

public import Bilayer.Ladder.Transit
public import Bilayer.Ladder.Data.RailsBulk0
public import Bilayer.Ladder.Data.RailsBulk1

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

def Af100 := closedStep 32 true Ah100 raw0 (initial 2)
theorem readAf100 :
    Reading true 2 (send (table false) (table false)
      (send (table true) (hit 0 0 (table true)) rho1)) Af100 :=
  go_twice tag0 readAh100 (by decide) (by decide +kernel)

theorem sumf100 : price 32 Af100 Bh000 = 225170743557552089588497797352312375258435473895579 := by decide +kernel

theorem bondf100 :
    (6018284170/10^10) ≤ raw table (fun b => diagonal (probIn b)) true
      (dot (0 : Fin 3) 0 0 * dot 2 0 0) := by
  rw [far_trace _ (table_ok.prior true).2]
  exact Reading.bound readAf100 readBh000 (by decide) (by decide) (by decide)
    sumf100 (by norm_num)

def Af101 := closedStep 32 true Ah101 raw0 (initial 2)
theorem readAf101 :
    Reading true 2 (send (table false) (table false)
      (send (table true) (hit 0 1 (table true)) rho1)) Af101 :=
  go_twice tag0 readAh101 (by decide) (by decide +kernel)

theorem sumf101 : price 32 Af101 Bh001 = 225289104160493649805117710048968436717727252345694 := by decide +kernel

theorem bondf101 :
    (6021447670/10^10) ≤ raw table (fun b => diagonal (probIn b)) true
      (dot (0 : Fin 3) 1 0 * dot 2 1 0) := by
  rw [far_trace _ (table_ok.prior true).2]
  exact Reading.bound readAf101 readBh001 (by decide) (by decide) (by decide)
    sumf101 (by norm_num)

def Af110 := closedStep 32 true Ah110 raw0 (initial 2)
theorem readAf110 :
    Reading true 2 (send (table false) (table false)
      (send (table true) (hit 1 0 (table true)) rho1)) Af110 :=
  go_twice tag0 readAh110 (by decide) (by decide +kernel)

theorem sumf110 : price 32 Af110 Bh010 = 88028686979877600111287625373343761246381381143400 := by decide +kernel

theorem bondf110 :
    (2352799679/10^10) ≤ raw table (fun b => diagonal (probIn b)) true
      (dot (0 : Fin 3) 0 1 * dot 2 0 1) := by
  rw [far_trace _ (table_ok.prior true).2]
  exact Reading.bound readAf110 readBh010 (by decide) (by decide) (by decide)
    sumf110 (by norm_num)

def Af111 := closedStep 32 true Ah111 raw0 (initial 2)
theorem readAf111 :
    Reading true 2 (send (table false) (table false)
      (send (table true) (hit 1 1 (table true)) rho1)) Af111 :=
  go_twice tag0 readAh111 (by decide) (by decide +kernel)

theorem sumf111 : price 32 Af111 Bh011 = 88284538653064454623975566373874998410648821635129 := by decide +kernel

theorem bondf111 :
    (2359637992/10^10) ≤ raw table (fun b => diagonal (probIn b)) true
      (dot (0 : Fin 3) 1 1 * dot 2 1 1) := by
  rw [far_trace _ (table_ok.prior true).2]
  exact Reading.bound readAf111 readBh011 (by decide) (by decide) (by decide)
    sumf111 (by norm_num)

def Af120 := closedStep 32 true Ah120 raw0 (initial 2)
theorem readAf120 :
    Reading true 2 (send (table false) (table false)
      (send (table true) (hit 2 0 (table true)) rho1)) Af120 :=
  go_twice tag0 readAh120 (by decide) (by decide +kernel)

theorem sumf120 : price 32 Af120 Bh020 = 87894563172466249499986471634112181962206130517717 := by decide +kernel

theorem bondf120 :
    (2349214865/10^10) ≤ raw table (fun b => diagonal (probIn b)) true
      (dot (0 : Fin 3) 0 2 * dot 2 0 2) := by
  rw [far_trace _ (table_ok.prior true).2]
  exact Reading.bound readAf120 readBh020 (by decide) (by decide) (by decide)
    sumf120 (by norm_num)

def Af121 := closedStep 32 true Ah121 raw0 (initial 2)
theorem readAf121 :
    Reading true 2 (send (table false) (table false)
      (send (table true) (hit 2 1 (table true)) rho1)) Af121 :=
  go_twice tag0 readAh121 (by decide) (by decide +kernel)

theorem sumf121 : price 32 Af121 Bh021 = 87431735084236970735445198563061382846633888162203 := by decide +kernel

theorem bondf121 :
    (2336844559/10^10) ≤ raw table (fun b => diagonal (probIn b)) true
      (dot (0 : Fin 3) 1 2 * dot 2 1 2) := by
  rw [far_trace _ (table_ok.prior true).2]
  exact Reading.bound readAf121 readBh021 (by decide) (by decide) (by decide)
    sumf121 (by norm_num)

end SquareBand.Input.Rails
