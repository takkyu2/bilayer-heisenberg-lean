module

public import Bilayer.Seventh.Transport
public import Bilayer.Seventh.Forward.LongPosStart
public import Bilayer.Seventh.Forward.LongPosFour
public import Bilayer.Seventh.Forward.LongPosFive
public import Bilayer.Seventh.Reverse.LongNegStart
public import Bilayer.Seventh.Reverse.LongNegFour
public import Bilayer.Seventh.Reverse.LongNegFive
public import Bilayer.Seventh.Ends.PrefixPositive
public import Bilayer.Seventh.Ends.PrefixNegative
public import Bilayer.Seventh.Ends.Positive
public import Bilayer.Seventh.Ends.Negative

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp.Long

theorem good_pos : Verified measure pos' lo hi 5 tailCap coupon := by
  refine renew (by decide) pos_prefix pos0 pos6 ?_
  intro j hj hk
  interval_cases j
  · exact pos1
  · exact pos2
  · exact pos3
  · exact pos4
  · exact pos5

theorem good_neg : Verified measure neg' hi lo 5 tailCap coupon := by
  refine renew (by decide) neg_prefix neg0 neg6 ?_
  intro j hj hk
  interval_cases j
  · exact neg1
  · exact neg2
  · exact neg3
  · exact neg4
  · exact neg5

end Bilayer.Triplet.Cluster.Stamp.Long
