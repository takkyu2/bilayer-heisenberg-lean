module

public import Bilayer.LevelFive.Verify.Left
public import Bilayer.LevelFive.Verify.Right

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Counted Paths


namespace LevelFive
open Interior


theorem slope_price {u w : ℝ} (hu : u ∈ Set.Icc 0 U) (hw : w ∈ Set.Icc 0 R)
    {d : ℕ} (hd : d ≤ 4) :
    Side.debit z₀ u p a b R (slope w) w gain d ≤ tag u d ∧
    (d ≤ 1 → smallPrice z₀ u (a+(slope w-w)) (b+w) d ≤ sharp+4*credit u) := by
  unfold slope
  split
  · exact low_edge hu ⟨hw.1,by assumption⟩ hd
  next h => exact high_edge hu ⟨le_of_not_ge h,hw.2⟩ hd

theorem charge_tag {g u : ℝ} (hg : G ≤ g) (hu : G+1/8-u ≤ g) {d : ℕ} (hd : d ≤ 4) :
    tag u d ≤ Marker.shared g sharp d := by
  unfold G at *
  interval_cases d <;> norm_num [tag,largeP,otherP,Marker.shared,G,sharp] <;> linarith

theorem at_three {u : ℝ} {d : ℕ} (hd : d ≤ 2) : tag u d ≤ largeP := by
  interval_cases d <;> norm_num [tag,largeP,otherP]

theorem off_one {u : ℝ} {d : ℕ} (hd : d ≤ 2) (he : d ≠ 1) : tag u d ≤ otherP := by
  simp [tag,hd,he]

end LevelFive

end Bilayer.Triplet.Cluster.Stamp
