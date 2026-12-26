module

public import Bilayer.Stamp.WindBind
public import Bilayer.Stamp.EastBind
public import Bilayer.Stamp.WindPosStart
public import Bilayer.Stamp.Short.WindNegStart
public import Bilayer.Stamp.WindPosFour
public import Bilayer.Stamp.Short.WindNegFour
public import Bilayer.Stamp.WindPosFive
public import Bilayer.Stamp.Rear.WindNegFive
public import Bilayer.Stamp.Ends.WindPosEnd
public import Bilayer.Stamp.Ends.WindNegEnd

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


namespace Wind

theorem good_pos : Verified measure pos lo hi 5 tailCap coupon := by
  refine ⟨by decide,pos0,pos6,?_⟩
  intro j hj hk
  interval_cases j
  · exact pos1
  · exact pos2
  · exact pos3
  · exact pos4
  · exact pos5

theorem good_neg : Verified measure neg hi lo 5 tailCap coupon := by
  refine ⟨by decide,neg0,neg6,?_⟩
  intro j hj hk
  interval_cases j
  · exact neg1
  · exact neg2
  · exact neg3
  · exact neg4
  · exact neg5

end Wind

end Bilayer.Triplet.Cluster.Stamp
