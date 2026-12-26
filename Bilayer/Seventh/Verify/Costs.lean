module

public import Bilayer.Seventh.Verify.Left
public import Bilayer.Seventh.Verify.Right

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Counted Paths


namespace Long


theorem slope_price {u w : ℝ} (hu : u ∈ Set.Icc 0 U) (hw : w ∈ Set.Icc 0 R)
    {d : ℕ} (hd : d ≤ 4) :
    Marker.debit Q u p (a+(slope w-w)) (b+w) gain d ≤ tag d ∧
    (d ≤ 1 → smallPrice z₀ u (a+(slope w-w)) (b+w) d ≤ sharp+4*credit u) := by
  unfold slope
  split
  · exact low_edge hu ⟨hw.1,by assumption⟩ hd
  next h => exact high_edge hu ⟨le_of_not_ge h,hw.2⟩ hd

theorem charge_tag {d : ℕ} (hd : d ≤ 4) :
    tag d ≤ Marker.shared G sharp d := by
  interval_cases d <;> norm_num [tag,largeP,otherP,Marker.shared,G,sharp,max_def]

theorem at_three {d : ℕ} (hd : d ≤ 2) : tag d ≤ largeP := by
  interval_cases d <;> norm_num [tag,largeP,otherP]

theorem off_one {d : ℕ} (hd : d ≤ 2) (he : d ≠ 1) : tag d ≤ otherP := by
  simp [tag,hd,he]

end Long

end Bilayer.Triplet.Cluster.Stamp
