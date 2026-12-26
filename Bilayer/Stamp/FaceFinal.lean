module

public import Bilayer.Stamp.FaceBind
public import Bilayer.Stamp.Short.FacePosStart
public import Bilayer.Stamp.Short.FaceNegStart
public import Bilayer.Stamp.Short.FacePosFour
public import Bilayer.Stamp.Short.FaceNegFour
public import Bilayer.Stamp.Ends.FacePosEnd
public import Bilayer.Stamp.Ends.FaceNegEnd

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


namespace Face

theorem good_pos : Verified measure pos lo hi 4 tailCap coupon := by
  refine ⟨by decide,pos0,pos6,?_⟩
  intro j hj hk
  interval_cases j
  · exact pos1
  · exact pos2
  · exact pos3
  · exact pos4

theorem good_neg : Verified measure neg hi lo 4 tailCap coupon := by
  refine ⟨by decide,neg0,neg6,?_⟩
  intro j hj hk
  interval_cases j
  · exact neg1
  · exact neg2
  · exact neg3
  · exact neg4

theorem four {g : ℝ} (hg : 490/96 ≤ g) {ψ : Wave (box 1 g)} (hψ : Ground (box 1 g) ψ) :
    RayleighGap (box 1 g) ψ (g-939/200) :=
  lower ⟨by decide,fun _ => rfl⟩ (by decide) hg charted_small good_pos good_neg hψ

end Face

end Bilayer.Triplet.Cluster.Stamp
