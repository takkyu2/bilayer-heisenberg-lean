module

public import Bilayer.Stamp.Price

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker

/-! Only the tail past the common layers has to be estimated afresh. -/

theorem prefix_congr {s : Units} {V W : Plan} {m : ℕ}
    (he : ∀ j ≤ m, layerRows j V = layerRows j W)
    (k : ℕ) (hk : k ≤ m) : prefixRows s V k = prefixRows s W k := by
  induction k with
  | zero => exact he 0 hk
  | succ k ih =>
    rw [prefixRows, prefixRows, ih (by omega), he _ hk]

theorem renew {s : Units} {V W : Plan} {m e : ℕ} {v : Rates} {L K : List ℕ}
    (hm : 0 < m) (he : ∀ j ≤ m, layerRows j V = layerRows j W)
    (h₀ : gathered (layerRows 0 W) = []) (ht : sumPlan s (later m V) ≤ e)
    (hp : ∀ j : ℕ, 0 < j → j ≤ m →
      checkTerms (reduced s) j L K (mergeTerms (gathered (prefixRows s W j))) v) :
    Verified s V L K m e v := by
  refine ⟨hm,by rw [he _ (Nat.zero_le _), h₀],ht,?_⟩
  intro j hj hk
  rw [prefix_congr he j hk]
  exact hp j hj hk

end Bilayer.Triplet.Cluster.Stamp
