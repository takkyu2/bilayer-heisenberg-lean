module

public import Bilayer.Stamp.Balance

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Weighted.Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows}

variable {α : Cell → R} {D : Finset R} {B H : Finset ℕ} {L K : List ℕ}

structure Rates where
  ceiling : ℕ
  first : ℕ
  second : ℕ
  deriving DecidableEq

def missed (v : ℕ) (f : ℕ → ℕ) (L : List ℕ) :=
  (L.map (fun k => v - f k)).sum

def checkTerms (s : Weighted.Units) (j : ℕ) (L K : List ℕ) (T : List Term) (v : Rates) :=
  let f := saved s j L K T
  Nat.ble (priceTerms s j T + missed v.first f L + missed v.second f K) v.ceiling

theorem missed_bound (v : ℕ) (f : ℕ → ℕ) (hs : ∀ k ∈ B, k ∈ L) (hL : L.Nodup) :
    B.card * v ≤ (∑ k ∈ B, f k) + missed v f L := by
  rw [← smul_eq_mul,← Finset.sum_const]
  have he : missed v f L = ∑ k ∈ L.toFinset, (v - f k) :=
    (List.sum_toFinset _ hL).symm
  rw [he]
  refine le_trans ?_ (add_le_add_right
    (Finset.sum_le_sum_of_subset (f:=fun k => v - f k)
      (show B ⊆ L.toFinset from fun k hk => List.mem_toFinset.mpr (hs _ hk))) _)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by omega

def Pays (D : Finset R) (b h : ℕ) (v : Rates) (x : Poly R) :=
  total (prune D x) + cash (b*v.first + h*v.second) ≤ cash v.ceiling

theorem covered {j : ℕ} {T : List Term} {v : Rates} (h : Domain s z t)
    (hL : L.Nodup) (hK : K.Nodup)
    (hb : ∀ k ∈ B, k ∈ L) (hh : ∀ k ∈ H, k ∈ K) (hd : Disjoint B H)
    (hB : ∀ k ∈ B ∪ H, α (pt k) ∈ D) (hc : checkTerms s j L K T v) :
    Pays D B.card H.card v ((t:ℂ)^j • sumAt α z T) := by
  simp only [checkTerms,Nat.ble_eq] at hc
  have ht := pruned_list h hB j L K T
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
end Bilayer.Triplet.Cluster.Stamp
