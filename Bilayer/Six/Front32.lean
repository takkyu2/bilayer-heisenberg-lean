module

public import Bilayer.Six.Portions

@[expose] public section
noncomputable section

namespace Bilayer.Dynamic.Six
open Translation Response Bilayer.Order
open Fourth

/-! Produced by scripts/six_front.py. The equality of integer rows
is verified in this module. -/

def end32 : Addr := ((3,2),true)

def rows32 : Lin := [
    (8651715,0,36),
    (8652035,0,36),
    (8685019,0,36),
    (8685303,0,36),
    (8685339,0,36),
    (8685387,0,36),
    (1876151613,0,-36),
    (1876152941,0,-18),
    (1876152989,0,-36),
    (1876396645,0,-36),
    (1876398021,0,-18),
    (2719974845,0,36),
    (2722187309,0,36),
    (2723072813,0,18),
    (3266100319,0,36),
    (3268199937,0,36),
    (3271434657,0,36),
    (9002151779,0,-36),
    (9011815259,0,36),
    (9287484815,0,36),
    (13271871429999,0,18),
    (13271912644927,0,36)]

set_option maxRecDepth 550000 in
set_option maxHeartbeats 0 in
theorem check32 :
    Identifies (leftArms end32) (rightArms end32) rows32 :=
  Identifies.direct (eq_of_beq (by decide +kernel))

theorem val32 {n : ℕ} {g : ℝ} {u : Wave (box n g)}
    (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u) :
    val u rows32 = 6912 * around u 5 end32 :=
  check32.five hn hg hu (by norm_num [Close,end32,Pauli.Patch.Inside])

end Bilayer.Dynamic.Six
