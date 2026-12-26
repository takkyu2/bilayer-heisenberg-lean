module

public import Bilayer.Seventh.Fee.Cost

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker

variable {s : Weighted.Units} {X Y Z H : Plan}

theorem both_prices (v : List (ℕ × ℕ)) (m k j : ℕ) (F : ℕ → Rows) (L : Records)
    (h : prices s (fresh m (xs L)) = prices s (fresh m (ys L))) :
    sumPlan s (later j (backward v m k F L)) = sumPlan s (later j (forward v m k F L)) := by
  rw [later_price,later_price]
  simp only [forward,backward,channel,show Nat.beq origin origin = true by decide,
    show Nat.beq right origin = false by decide,Bool.false_eq_true,↓reduceIte,
    prices_stencil origin right v h]

end Bilayer.Triplet.Cluster.Stamp
