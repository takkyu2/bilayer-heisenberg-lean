module

public import Bilayer.Stamp.Touch

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Weighted.Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows}

variable {α : Cell → R} {D : Finset R} {B : Finset ℕ} {L K : List ℕ}

theorem pruned_term (h : Domain s z t) (hB : ∀ k ∈ B, α (pt k) ∈ D)
    (j : ℕ) (L K : List ℕ) (e : Term) :
    t^j * total (prune D (joinedAt α z e)) +
      cash (∑ k ∈ B, refund s j L K e k) ≤ cash (Term.fee s j e) := by
  by_cases h' : ∃ k ∈ B, k ∈ picks L K e
  · obtain ⟨k,hk,he⟩ := h'
    rw [removed (picks_sub he) (hB k hk),total_zero,mul_zero,zero_add]
    exact cash_mono (refund_le ..)
  rw [Finset.sum_eq_zero (fun k hk => ?_),cash_zero,add_zero]
  · exact (mul_le_mul_of_nonneg_left (prune_total ..)
      (pow_nonneg h.nonneg _)).trans (fee_bound α h j e)
  have hem : k ∉ picks L K e := fun hh => h' ⟨_,hk,hh⟩
  simp [refund,hem]

def saved (s : Weighted.Units) (j : ℕ) (L K : List ℕ) (T : List Term) (k : ℕ) :=
  (T.map fun e => refund s j L K e k).sum

theorem pruned_list (h : Domain s z t) (hB : ∀ k ∈ B, α (pt k) ∈ D)
    (j : ℕ) (L K : List ℕ) (T : List Term) :
    t^j * total (prune D (sumAt α z T)) +
      cash (∑ k ∈ B, saved s j L K T k) ≤ cash (priceTerms s j T) := by
  have ht := h.nonneg
  induction T with
  | nil => simp [sumAt,saved,priceTerms]
  | cons e T ih =>
    have hs : ∀ k, saved s j L K (e :: T) k =
        refund s j L K e k + saved s j L K T k := fun _ => rfl
    simp only [sumAt_cons,map_add,hs,Finset.sum_add_distrib,cash_add,priceTerms,List.map_cons,
      List.sum_cons] at ih ⊢
    have hb := mul_le_mul_of_nonneg_left
      (total_add (prune D (joinedAt α z e)) (prune D (sumAt α z T))) (pow_nonneg ht j)
    linarith only [hb,ih,pruned_term h hB j L K e]
end Bilayer.Triplet.Cluster.Stamp
