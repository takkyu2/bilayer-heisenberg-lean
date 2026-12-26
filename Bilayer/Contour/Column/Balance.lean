module

public import Bilayer.Contour.Column.Touch

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp.Packets
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Weighted.Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows}

variable {α : Cell → R} {D : Finset R} {B : Finset ℕ} {L K : List ℕ}

theorem pruned_term (h : Domain s z t) (hB : ∀ k ∈ B, α (pt k) ∈ D)
    (j : ℕ) (L K : List ℕ) (e : Rows) (he₀ : Loops.valid e) :
    t^j * total (prune D (amountAt α z e)) +
      cash (∑ k ∈ B, refund s j L K e k) ≤ cash (Loops.fee s j e) := by
  by_cases h' : ∃ k ∈ B, k ∈ picks L K e
  · obtain ⟨k,hk,he⟩ := h'
    rw [removed he₀ (picks_sub he) (hB k hk),total_zero,mul_zero,zero_add]
    exact cash_mono (refund_le ..)
  rw [Finset.sum_eq_zero (fun k hk => ?_),cash_zero,add_zero]
  · exact (mul_le_mul_of_nonneg_left (prune_total ..)
      (pow_nonneg h.nonneg _)).trans (Loops.fee_at α h j he₀)
  have hem : k ∉ picks L K e := fun hh => h' ⟨_,hk,hh⟩
  simp [refund,hem]

def saved (s : Weighted.Units) (j : ℕ) (L K : List ℕ) (T : List Rows) (k : ℕ) :=
  (T.map fun e => refund s j L K e k).sum

def priceTerms (s : Weighted.Units) (j : ℕ) (T : List Rows) :=
  (T.map (Loops.fee s j)).sum

theorem pruned_list (h : Domain s z t) (hB : ∀ k ∈ B, α (pt k) ∈ D)
    (j : ℕ) (L K : List ℕ) (T : List Rows) (hT : ∀ e ∈ T, Loops.valid e) :
    t^j * total (prune D (amountAt α z T.flatten)) +
      cash (∑ k ∈ B, saved s j L K T k) ≤ cash (priceTerms s j T) := by
  have ht := h.nonneg
  induction T with
  | nil => simp [amountAt,saved,priceTerms]
  | cons e T ih =>
    rw [List.forall_mem_cons] at hT
    specialize ih hT.2
    have hs : ∀ k, saved s j L K (e :: T) k =
        refund s j L K e k + saved s j L K T k := fun _ => rfl
    simp only [List.flatten_cons,amountAt_append,map_add,hs,Finset.sum_add_distrib,cash_add,priceTerms,List.map_cons,
      List.sum_cons] at ih ⊢
    have hb := mul_le_mul_of_nonneg_left
      (total_add (prune D (amountAt α z e)) (prune D (amountAt α z T.flatten))) (pow_nonneg ht j)
    linarith only [hb,ih,pruned_term h hB j L K e hT.1]
end Bilayer.Triplet.Cluster.Stamp.Packets
