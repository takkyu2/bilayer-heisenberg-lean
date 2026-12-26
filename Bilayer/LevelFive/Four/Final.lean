module

public import Bilayer.LevelFive.Four.Bind
public import Bilayer.LevelFive.Four.PosStart
public import Bilayer.LevelFive.Four.NegStart
public import Bilayer.LevelFive.Four.PosFour
public import Bilayer.LevelFive.Four.PosFive
public import Bilayer.LevelFive.Four.NegFour
public import Bilayer.LevelFive.Four.NegFive
public import Bilayer.LevelFive.Four.PosEnd
public import Bilayer.LevelFive.Four.NegEnd

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


namespace Pocket

theorem good_pos : Packets.Verified measure pos lo hi 5 tailCap coupon := by
  refine ⟨by decide,pos0,pos6,?_⟩
  intro j hj hk
  interval_cases j
  · exact pos1
  · exact pos2
  · exact pos3
  · exact pos4
  · exact pos5

theorem good_neg : Packets.Verified measure neg hi lo 5 tailCap coupon := by
  refine ⟨by decide,neg0,neg6,?_⟩
  intro j hj hk
  interval_cases j
  · exact neg1
  · exact neg2
  · exact neg3
  · exact neg4
  · exact neg5

theorem four {g : ℝ} (hg : 5 ≤ g) {ψ : Wave (box 1 g)} (hψ : Ground (box 1 g) ψ) :
    RayleighGap (box 1 g) ψ (g-939/200) :=
  lower ⟨by decide,fun _ => rfl⟩ (by decide) hg charted_small good_pos good_neg hψ

end Pocket

end Bilayer.Triplet.Cluster.Stamp
