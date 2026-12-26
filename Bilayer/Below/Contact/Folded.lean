module

public import Bilayer.Below.Contact.Ledger
public import Bilayer.Below.Short.Base

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp.Contact
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


open Slices.Small6 (nearPairs stock localData)
open Slices.Small6.InnerFour (watchPoints left rightHand middle bottom leftFee rightFee)

set_option maxRecDepth 1200000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Folded

def cap : ℕ := 22793600226

theorem forward_ok :
    feasible InnerFour.measure nearPairs left rightHand middle bottom
      (contracted InnerFour.measure 5 leftFee rightFee) InnerFour.lo 5 cap := by
  unfold feasible
  decide +kernel

theorem reverse_ok :
    feasible InnerFour.measure nearPairs rightHand left middle bottom
      (contracted InnerFour.measure 5 leftFee rightFee) InnerFour.hi 5 cap := by
  unfold feasible
  decide +kernel

end Folded

end Bilayer.Triplet.Cluster.Stamp.Contact
