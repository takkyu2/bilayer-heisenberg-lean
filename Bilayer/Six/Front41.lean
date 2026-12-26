module

public import Bilayer.Six.Portions

@[expose] public section
noncomputable section

namespace Bilayer.Dynamic.Six
open Translation Response Bilayer.Order
open Fourth

/-! Produced by scripts/six_front.py. The equality of integer rows
is verified in this module. -/

def end41 : Addr := ((4,1),true)

def rows41 : Lin := [
    (243689589,0,36),
    (2053906933,0,-36),
    (2054419701,0,-36),
    (2058395591,0,36),
    (2722190117,0,18),
    (3817643069,0,36),
    (9283397989,0,-18),
    (9287486127,0,36),
    (9287489519,0,36),
    (9293222627,0,36),
    (13271912656927,0,36)]

set_option maxRecDepth 550000 in
set_option maxHeartbeats 0 in
theorem check41 :
    Identifies (leftArms end41) (rightArms end41) rows41 :=
  Identifies.direct (eq_of_beq (by decide +kernel))

theorem val41 {n : ℕ} {g : ℝ} {u : Wave (box n g)}
    (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u) :
    val u rows41 = 6912 * around u 5 end41 :=
  check41.five hn hg hu (by norm_num [Close,end41,Pauli.Patch.Inside])

end Bilayer.Dynamic.Six
