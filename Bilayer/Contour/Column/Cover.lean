module

public import Bilayer.Contour.Column.Balance

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp.Packets
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Weighted.Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows}

variable {α : Cell → R} {D : Finset R} {B H : Finset ℕ} {L K : List ℕ}

def checkTerms (s : Weighted.Units) (j : ℕ) (L K : List ℕ) (T : List Rows) (v : Rates) :=
  let f := saved s j L K T
  Nat.ble (priceTerms s j T + missed v.first f L + missed v.second f K) v.ceiling

theorem covered {j : ℕ} {T : List Rows} {v : Rates} (h : Domain s z t)
    (hL : L.Nodup) (hK : K.Nodup)
    (hb : ∀ k ∈ B, k ∈ L) (hh : ∀ k ∈ H, k ∈ K) (hd : Disjoint B H)
    (hB : ∀ k ∈ B ∪ H, α (pt k) ∈ D) (hts : ∀ e ∈ T, Loops.valid e)
    (hc : checkTerms s j L K T v) :
    Pays D B.card H.card v ((t:ℂ)^j • amountAt α z T.flatten) := by
  simp only [checkTerms,Nat.ble_eq] at hc
  have ht := pruned_list h hB j L K T hts
  let f := saved s j L K T
  have h₁ := missed_bound v.first f hb hL
  have h₂ := missed_bound v.second f hh hK
  have h₃ : B.card * v.first + H.card * v.second ≤
      (∑ k ∈ B ∪ H, f k) + missed v.first f L + missed v.second f K := by
    rw [Finset.sum_union hd]
    omega
  have ha := cash_mono h₃
  have he := cash_mono hc
  rw [Pays,map_smul,total_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.nonneg]
  simp only [cash_add] at ha he ⊢
  unfold f at ha
  linarith only [ha,he,ht]
end Bilayer.Triplet.Cluster.Stamp.Packets
