module

public import Bilayer.Seventh.Preserve.Whole

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Preserve
open Function Translation Diagram.Compact Weighted Overlap Slices

variable {j k m n : ℕ} {A B C D X Y Z H : Plan}

open Slices.Wide7

set_option maxRecDepth 150000
set_option maxHeartbeats 50000000
set_option Elab.async false

theorem kept6 : keeps 5 Wide6.mask (cap 6 Wide6.whole) = true := by decide +kernel

theorem kept7 : keeps 5 mask (cap 7 whole) = true := by decide +kernel

theorem same_retain : Agree 5 result Wide6.result := by
  have h₆ : Agree 5 Wide6.result Wide6.whole :=
    retain_agree (by decide : 5 ≤ 6) kept6
  have h₇ : Agree 5 result whole := retain_agree (by decide : 5 ≤ 7) kept7
  exact Eq.trans h₇ (Eq.trans same_response (Eq.symm h₆))

end Bilayer.Triplet.Cluster.Diagram.Preserve
