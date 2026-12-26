module

public import Bilayer.Contour.Column.Cover
public import Bilayer.Stamp.Valid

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
  {v : Rates} {e : ℕ}

def Verified (s : Weighted.Units) (V : Plan) (L K : List ℕ) (m e : ℕ) (v : Rates) :=
  0 < m ∧ gathered (layerRows 0 V) = [] ∧
  sumPlan s (later m V) ≤ e ∧
  ∀ j : ℕ, 0 < j → j ≤ m →
    checkTerms (reduced s) j L K (Loops.groups (Loops.sortedRows (gathered (prefixRows s V j)))) v

theorem amounts (α : Cell → R) (T : Rows) :
    amountAt α z (Loops.groups (Loops.sortedRows T)).flatten = amountAt α z T := by
  rw [Loops.groups_flat,amountAt,amountAt]
  exact List.Perm.sum_eq ((Loops.sortedRows_perm T).map _)

theorem Verified.priced (hv : Verified s V L K m e v)
    (h : Domain s z t) (hL : L.Nodup) (hK : K.Nodup)
    (hb : ∀ k ∈ B, k ∈ L) (hh : ∀ k ∈ H, k ∈ K) (hd : Disjoint B H)
    (hB : ∀ k ∈ B ∪ H, α (pt k) ∈ D) :
    ∀ j, 0 < j → j ≤ m →
      total (prune D (atMost α z s.limit V j)) ≤ allowance v B.card H.card := by
  intro j hj hm
  rw [← prefix_eq h,← amountAt_gathered,← amounts]
  exact (covered (reduced_domain h) hL hK hb hh hd hB (Loops.groups_valid _) (hv.2.2.2 j hj hm)).bound

theorem Verified.control (hv : Verified s V L K m e v)
    (h : Domain s z t) (hpos : 0 < s.limit)
    (hL : L.Nodup) (hK : K.Nodup)
    (hb : ∀ k ∈ B, k ∈ L) (hh : ∀ k ∈ H, k ∈ K) (hd : Disjoint B H)
    (hB : ∀ k ∈ B ∪ H, α (pt k) ∈ D) (hp : ValidAt s α z t V) :
    total (prune D (readAt α z t V)) ≤ (t/s.limit)*allowance v B.card H.card + cash e := by
  have h0 (r : ℝ) : prune D (atMost α z r V 0) = 0 := by
    rw [atMost_zero,← amountAt_gathered,hv.2.1,show amountAt α z [] = 0 by rfl,map_zero]
  have hh' := hv.priced h hL hK hb hh hd hB
  have hi := abel_bound (F:=fun j => prune D (atMost α z (t/s.limit*s.limit) V j))
    (G:=fun j => prune D (atMost α z s.limit V j))
    (div_nonneg h.nonneg hpos.le) ((div_le_one hpos).mpr h.le)
    (h0 (t/s.limit*s.limit)) (h0 s.limit) (clipped_step α z s.limit (t/s.limit) V D) hv.1 hh'
  rw [div_mul_cancel₀ _ hpos.ne'] at hi
  have htail : ValidAt s α z t (later m V) :=
    fun _ ha => hp _ (List.mem_filter.mp ha).1
  have ht := (prune_total D _).trans (htail.bound.trans (cash_mono hv.2.2.1))
  have he : readAt α z t V = atMost α z t V m + readAt α z t (later m V) := by
    rw [atMost,sub_add_cancel]
  rw [he,map_add]
  exact (total_add _ _).trans (add_le_add hi ht)
end Bilayer.Triplet.Cluster.Stamp.Packets
