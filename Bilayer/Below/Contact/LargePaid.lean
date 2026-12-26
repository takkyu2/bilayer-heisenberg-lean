module

public import Bilayer.Below.Contact.Large
public import Bilayer.Below.Expense.Left
public import Bilayer.Below.Expense.Right
public import Bilayer.Below.Expense.Both
public import Bilayer.Below.Expense.Local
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

theorem forward_paid :
    Approval Below.measure watchPoints nearPairs 7 6 localData stock false Long.lo 5 cap :=
  checked Slices.Below.left_marks Slices.Below.right_marks Slices.Below.both_marks
    Slices.Below.bottom_marks Slices.Below.left_ordinary Slices.Below.right_ordinary forward_ok

theorem reverse_paid :
    Approval Below.measure watchPoints nearPairs 7 6 localData stock true Long.hi 5 cap :=
  checked Slices.Below.left_marks Slices.Below.right_marks Slices.Below.both_marks
    Slices.Below.bottom_marks Slices.Below.left_ordinary Slices.Below.right_ordinary reverse_ok

end Large

end Bilayer.Triplet.Cluster.Stamp.Contact
