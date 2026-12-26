module

public import Bilayer.Below.Contact.LargePaid
public import Bilayer.Seventh.Join
public import Bilayer.Below.Expense.All9
public import Bilayer.Below.Expense.Join
public import Bilayer.Below.Expense.Complete9
public import Bilayer.Stride.Assemble

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp.Below
open Long (pos' neg' lo hi)
open Function Translation Diagram Diagram.Compact Diagram.Weighted Diagram.Slices.Wide7

theorem lower {g : ℝ} {n : ℕ} (hc : chart.Fits n) (hn : 0 < n) (hg : 49752/10000 ≤ g)
    (ha : Charted n lo hi)
    (hp : Packets.Verified measure pos' lo hi 5 tailCap coupon)
    (hq : Packets.Verified measure neg' hi lo 5 tailCap coupon)
    {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-939/200) :=
  assemble_stride recovered Diagram.Slices.Below.steps9 Diagram.Slices.Below.funded9
    Diagram.Slices.Below.rest9 hc hn hg ha hp hq Contact.Large.forward_paid Contact.Large.reverse_paid hψ

end Bilayer.Triplet.Cluster.Stamp.Below
