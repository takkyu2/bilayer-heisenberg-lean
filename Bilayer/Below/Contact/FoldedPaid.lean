module

public import Bilayer.Below.Contact.Folded
public import Bilayer.Below.Short.Left
public import Bilayer.Below.Short.Right
public import Bilayer.Below.Short.Both
public import Bilayer.Below.Short.Local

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

theorem forward_paid :
    Approval InnerFour.measure watchPoints nearPairs 6 5 localData stock false InnerFour.lo 5 cap :=
  checked Slices.Small6.InnerFour.left_marks Slices.Small6.InnerFour.right_marks Slices.Small6.InnerFour.both_marks
    Slices.Small6.InnerFour.bottom_marks Slices.Small6.InnerFour.left_ordinary Slices.Small6.InnerFour.right_ordinary forward_ok

theorem reverse_paid :
    Approval InnerFour.measure watchPoints nearPairs 6 5 localData stock true InnerFour.hi 5 cap :=
  checked Slices.Small6.InnerFour.left_marks Slices.Small6.InnerFour.right_marks Slices.Small6.InnerFour.both_marks
    Slices.Small6.InnerFour.bottom_marks Slices.Small6.InnerFour.left_ordinary Slices.Small6.InnerFour.right_ordinary reverse_ok

end Folded

end Bilayer.Triplet.Cluster.Stamp.Contact
