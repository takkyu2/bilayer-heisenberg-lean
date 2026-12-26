module

public import Bilayer.Contact.Pay

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function Translation Spin Corner Paths

open Counted
variable {f : ℕ → ℝ}
variable {n : ℕ} {i j k : Rung n} {M : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u v A B r b t G K : ℝ}


/-- The three-site estimate pays the gap once using a degree which is
    not one. The usual charge distribution starts at cardinality four. -/
theorem contact_projected (hc : Grant z u v A B f C) (hn : 0 < n)
    (hz : 0 < z) (hz' : 2*z^2+B ≤ 1) (hq : 2/9 ≤ q z)
    (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (ha : 18*stake z v ≤ A) (hb : 0 ≤ B)
    (hK : K ≤ G) {P Q : ℝ} (hk : 2*P+Q ≤ 2*G+K)
    (hs : ∀ d ≤ 1, smallPrice z u A B d ≤ K + 4*credit u)
    (hp : ∀ d ≤ 4, cost z u v A B f d ≤ Counted.charge G K 4 d + 4*credit (raised u))
    (h : ∀ d ≤ 2, cost z u v A B f d ≤ P + 4*credit (raised u))
    (h' : ∀ d ≤ 2, d ≠ 1 → cost z u v A B f d ≤ Q + 4*credit (raised u))
    (hy : Y 0 = 0) :
    total (stripVac (column z (raised u) C Y)) + (G-K)*total Y ≤
      (G + 4*credit (raised u)) * total (number Y) := by
  refine project_sum hy ?_
  intro S hS y hY
  rcases le_or_gt S.card 2 with hm|hm
  · exact two_fixed hc.1.1.1 hn hz hu hK hs hS hm hY
  by_cases he : S.card = 3
  · exact triple_support hc hn hz hz' hq hu hu' hv hv' ha hb hk h h' he hY
  exact large_support hc hn hz hz' hq hu hu' hv hv' ha hb hK hp hS (by omega) hY

end Bilayer.Triplet.Cluster.Marker
