module

public import Bilayer.LevelFive.Reverse.Prefix
public import Bilayer.LevelFive.Reverse.Checked
public import Bilayer.LevelFive.Reverse.Early

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Stamp.LevelFive.Reverse
open Diagram Diagram.Compact Diagram.Weighted
open Long (neg lo hi)

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem complete {j : ℕ} (hj : 0 < j) (hm : j ≤ 5) : qualifies neg hi lo j := by
  interval_cases j
  · exact early1
  · exact early2
  · exact early3
  · exact early4
  unfold qualifies
  rw [gathered_eq]
  exact score

end Bilayer.Triplet.Cluster.Stamp.LevelFive.Reverse
