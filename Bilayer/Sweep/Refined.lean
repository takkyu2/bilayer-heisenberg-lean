module

public import Bilayer.Sweep.Tables

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Sweep
open Translation Response Bilayer.Order

variable {P : Period} {n : ℕ} {g : ℝ}

open RP (Link)

/-! # Rational settings for the variational energy -/

set_option maxRecDepth 12000
set_option maxHeartbeats 30000000

def setting0 : ℕ → ℕ
  | 0 => 1147
  | 1 => 0
  | 2 => 488
  | _ => 0

theorem verified0 : Verified setting0 65768612 8024606 := by
  unfold Verified Charge
  constructor <;> decide +kernel

def setting100 : ℕ → ℕ
  | 0 => 1115
  | 1 => 89
  | 2 => 474
  | _ => 38

theorem verified100 : Verified setting100 65729227 8808327 := by
  unfold Verified Charge
  constructor <;> decide +kernel

def setting190 : ℕ → ℕ
  | 0 => 1088
  | 1 => 169
  | 2 => 462
  | _ => 73

theorem verified190 : Verified setting190 65627091 9511543 := by
  unfold Verified Charge
  constructor <;> decide +kernel

def setting225 : ℕ → ℕ
  | 0 => 1077
  | 1 => 200
  | 2 => 457
  | _ => 86

theorem verified225 : Verified setting225 65569866 9787107 := by
  unfold Verified Charge
  constructor <;> decide +kernel

def setting280 : ℕ → ℕ
  | 0 => 1061
  | 1 => 249
  | 2 => 450
  | _ => 107

theorem verified280 : Verified setting280 65461751 10215248 := by
  unfold Verified Charge
  constructor <;> decide +kernel

def setting335 : ℕ → ℕ
  | 0 => 1045
  | 1 => 298
  | 2 => 443
  | _ => 128

theorem verified335 : Verified setting335 65329798 10644735 := by
  unfold Verified Charge
  constructor <;> decide +kernel

def setting1350 : ℕ → ℕ
  | 0 => 815
  | 1 => 1230
  | 2 => 342
  | _ => 529

theorem verified1350 : Verified setting1350 58892051 18345366 := by
  unfold Verified Charge
  constructor <;> decide +kernel

def setting1410 : ℕ → ℕ
  | 0 => 805
  | 1 => 1286
  | 2 => 338
  | _ => 555

theorem verified1410 : Verified setting1410 58293645 18779054 := by
  unfold Verified Charge
  constructor <;> decide +kernel

def setting1470 : ℕ → ℕ
  | 0 => 795
  | 1 => 1343
  | 2 => 333
  | _ => 581

theorem verified1470 : Verified setting1470 57660471 19218762 := by
  unfold Verified Charge
  constructor <;> decide +kernel

def setting1510 : ℕ → ℕ
  | 0 => 789
  | 1 => 1381
  | 2 => 330
  | _ => 598

theorem verified1510 : Verified setting1510 57234277 19504758 := by
  unfold Verified Charge
  constructor <;> decide +kernel

def setting1550 : ℕ → ℕ
  | 0 => 783
  | 1 => 1419
  | 2 => 327
  | _ => 616

theorem verified1550 : Verified setting1550 56792143 19793710 := by
  unfold Verified Charge
  constructor <;> decide +kernel

def setting1610 : ℕ → ℕ
  | 0 => 774
  | 1 => 1476
  | 2 => 323
  | _ => 643

theorem verified1610 : Verified setting1610 56113748 20223028 := by
  unfold Verified Charge
  constructor <;> decide +kernel

end Bilayer.Sweep
