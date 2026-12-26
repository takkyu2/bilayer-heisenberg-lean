module

public import Bilayer.Contour.Column.Payment

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp.Packets
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Weighted.Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows}

variable {α : Cell → R} {D : Finset R}

/-! # Price of supports removed by a local occupation -/

def footprint : Rows → List ℕ
  | [] => []
  | e::_ => Loops.ends e.2

theorem removed {e : Rows} {k : ℕ} (he : Loops.valid e)
    (h : k ∈ footprint e) (hk : α (pt k) ∈ D) :
    prune D (amountAt α z e) = 0 := by
  cases e with
  | nil => simp [footprint] at h
  | cons e T =>
    have ha : Loops.common e.2 (e::T) := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact List.Perm.refl _
      exact (show Loops.common _ _ from he) _ ht
    rw [Loops.net_common α z ha,map_smul,prune_vanish hk,smul_zero]
    apply (Loops.one_support (α ∘ pt) ha).filled
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (f:=α ∘ pt) h)

def picks (L K : List ℕ) (e : Rows) : List ℕ :=
  let P := L.filter fun k => (footprint e).contains k
  if P.isEmpty then K.filter fun k => (footprint e).contains k else P

theorem picks_sub {L K : List ℕ} {e : Rows} {k : ℕ} (h : k ∈ picks L K e) :
    k ∈ footprint e := by
  unfold picks at h
  dsimp only at h
  split at h <;> exact List.contains_iff_mem.mp (List.mem_filter.mp h).2

def refund (s : Weighted.Units) (j : ℕ) (L K : List ℕ) (e : Rows) (k : ℕ) :=
  let S := picks L K e
  if S.contains k then Loops.fee s j e / S.length else 0

theorem refund_le (s : Weighted.Units) (j : ℕ) (L K : List ℕ) (e : Rows)
    (B : Finset ℕ) :
    ∑ k ∈ B, refund s j L K e k ≤ Loops.fee s j e := by
  unfold refund
  dsimp only
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  refine le_trans ?_ (Nat.mul_div_le (Loops.fee s j e) (picks L K e).length)
  gcongr
  apply le_trans _ (List.toFinset_card_le _)
  apply Finset.card_le_card
  intro k h
  exact List.mem_toFinset.mpr <| List.contains_iff_mem.mp <| (Finset.mem_filter.mp h).2
end Bilayer.Triplet.Cluster.Stamp.Packets
