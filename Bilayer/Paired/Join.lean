module

public import Bilayer.Seventh.Join
public import Bilayer.Paired.Expense.All
public import Bilayer.Paired.Expense.Complete
public import Bilayer.Paired.Bind

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp.Paired
open Long (pos' neg' lo hi)
open Function Translation Diagram Diagram.Compact Diagram.Weighted Diagram.Slices.Wide7

theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 241/48 ≤ g)
    (ha : Charted n lo hi)
    (hp : Packets.Verified measure pos' lo hi 5 tailCap coupon)
    (hq : Packets.Verified measure neg' hi lo 5 tailCap coupon)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-939/200) :=
  assemble recovered steps Diagram.Slices.Paired.funded Diagram.Slices.Paired.rest hc hn hg ha hp hq hψ

end Bilayer.Triplet.Cluster.Stamp.Paired
