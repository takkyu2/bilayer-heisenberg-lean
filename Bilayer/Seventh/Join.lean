module

public import Bilayer.Seventh.Tables.Wide7Sums
public import Bilayer.Seventh.TableJoin
public import Bilayer.Seventh.Expense.All
public import Bilayer.Seventh.Tables.Wide7Tail
public import Bilayer.Seventh.Bind

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices.Wide7
open Function Translation Compact Weighted

theorem steps : ∀ j ≤ 7, Represents chart (panels stock result j) (coefficients j) := by
  intro j hj
  interval_cases j
  · exact rep0
  · exact rep1
  · exact rep2
  · exact rep3
  · exact rep4
  · exact rep5
  · exact rep6
  · exact rep7

end Bilayer.Triplet.Cluster.Diagram.Slices.Wide7

namespace Bilayer.Triplet.Cluster.Stamp.Long
open Function Translation Diagram Diagram.Compact Diagram.Weighted Diagram.Slices.Wide7

theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 488/96 ≤ g)
    (ha : Charted n lo hi)
    (hp : Verified measure pos' lo hi 5 tailCap coupon)
    (hq : Verified measure neg' hi lo 5 tailCap coupon)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-939/200) :=
  assemble recovered steps funded rest hc hn hg ha hp hq hψ

end Bilayer.Triplet.Cluster.Stamp.Long
