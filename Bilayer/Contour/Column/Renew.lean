module

public import Bilayer.Seventh.Transport
public import Bilayer.Contour.Column.Init

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker

namespace Packets

theorem renew {s : Units} {V W : Plan} {m e : ℕ} {v : Rates} {L K : List ℕ}
    (hm : 0 < m) (he : ∀ j ≤ m, layerRows j V = layerRows j W)
    (h₀ : gathered (layerRows 0 W) = []) (ht : sumPlan s (later m V) ≤ e)
    (hp : ∀ j : ℕ, 0 < j → j ≤ m →
      checkTerms (reduced s) j L K (Loops.groups (Loops.sortedRows (gathered (prefixRows s W j)))) v) :
    Verified s V L K m e v := by
  refine ⟨hm,by rw [he _ (Nat.zero_le _), h₀],ht,?_⟩
  intro j hj hk
  rw [prefix_congr he j hk]
  exact hp j hj hk

end Packets

end Bilayer.Triplet.Cluster.Stamp
