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

def setting380 : ℕ → ℕ
  | 0 => 1032
  | 1 => 339
  | 2 => 438
  | _ => 146

theorem verified380 : Verified setting380 65202444 11001054 := by
  unfold Verified Charge
  constructor <;> decide +kernel

def setting520 : ℕ → ℕ
  | 0 => 994
  | 1 => 465
  | 2 => 421
  | _ => 199

theorem verified520 : Verified setting520 64713244 12088477 := by
  unfold Verified Charge
  constructor <;> decide +kernel

def setting740 : ℕ → ℕ
  | 0 => 939
  | 1 => 665
  | 2 => 397
  | _ => 284

theorem verified740 : Verified setting740 63645563 13784826 := by
  unfold Verified Charge
  constructor <;> decide +kernel

def setting980 : ℕ → ℕ
  | 0 => 885
  | 1 => 885
  | 2 => 373
  | _ => 378

theorem verified980 : Verified setting980 62079424 15607185 := by
  unfold Verified Charge
  constructor <;> decide +kernel

def setting1180 : ℕ → ℕ
  | 0 => 845
  | 1 => 1071
  | 2 => 356
  | _ => 458

theorem verified1180 : Verified setting1180 60470836 17097093 := by
  unfold Verified Charge
  constructor <;> decide +kernel

def setting1280 : ℕ → ℕ
  | 0 => 827
  | 1 => 1164
  | 2 => 348
  | _ => 500

theorem verified1280 : Verified setting1280 59566389 17832522 := by
  unfold Verified Charge
  constructor <;> decide +kernel

end Bilayer.Sweep
