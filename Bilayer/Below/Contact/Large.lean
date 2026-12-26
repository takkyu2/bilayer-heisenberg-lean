module

public import Bilayer.Below.Contact.Ledger
public import Bilayer.Below.Expense.Base
public import Bilayer.Below.Column.Init
public import Bilayer.Seventh.Points

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp.Contact
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


open Slices.Wide7 (nearPairs stock localData)
open Slices.Below (watchPoints left rightHand middle bottom leftFee rightFee)

set_option maxRecDepth 1200000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Large

def cap : ℕ := 32275825612

theorem forward_ok :
    feasible Below.measure nearPairs left rightHand middle bottom
      (contracted Below.measure 6 leftFee rightFee) Long.lo 5 cap := by
  unfold feasible
  decide +kernel

theorem reverse_ok :
    feasible Below.measure nearPairs rightHand left middle bottom
      (contracted Below.measure 6 leftFee rightFee) Long.hi 5 cap := by
  unfold feasible
  decide +kernel

end Large

end Bilayer.Triplet.Cluster.Stamp.Contact
