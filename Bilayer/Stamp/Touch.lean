module

public import Bilayer.Stamp.Merge

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Weighted.Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows}

variable {α : Cell → R} {D : Finset R}

/-! # Price of supports removed by a local occupation -/

def footprint : Term → List ℕ
  | .one r => sites r.2
  | .four f _ _ _ => [f.a,f.b,f.c,f.d]

theorem removed {e : Term} {k : ℕ} (h : k ∈ footprint e) (hk : α (pt k) ∈ D) :
    prune D (joinedAt α z e) = 0 := by
  cases e with
  | one r =>
    rw [joinedAt,net,map_smul,prune_vanish hk (weave_filled _ _ _),smul_zero]
    rw [ends_decode]
    exact List.mem_map_of_mem h
  | four f a b c =>
    rw [joinedAt,map_smul,prune_vanish hk ((joined_lies _ _ _ _ a b c).filled _),smul_zero]
    simp only [footprint,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> simp

def picks (L K : List ℕ) (e : Term) : List ℕ :=
  let P := L.filter fun k => (footprint e).contains k
  if P.isEmpty then K.filter fun k => (footprint e).contains k else P

theorem picks_sub {L K : List ℕ} {e : Term} {k : ℕ} (h : k ∈ picks L K e) :
    k ∈ footprint e := by
  unfold picks at h
  dsimp only at h
  split at h <;> exact List.contains_iff_mem.mp (List.mem_filter.mp h).2

def refund (s : Weighted.Units) (j : ℕ) (L K : List ℕ) (e : Term) (k : ℕ) :=
  let S := picks L K e
  if S.contains k then Term.fee s j e / S.length else 0

theorem refund_le (s : Weighted.Units) (j : ℕ) (L K : List ℕ) (e : Term)
    (B : Finset ℕ) :
    ∑ k ∈ B, refund s j L K e k ≤ Term.fee s j e := by
  unfold refund
  dsimp only
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  refine le_trans ?_ (Nat.mul_div_le (Term.fee s j e) (picks L K e).length)
  gcongr
  apply le_trans _ (List.toFinset_card_le _)
  apply Finset.card_le_card
  intro k h
  exact List.mem_toFinset.mpr <| List.contains_iff_mem.mp <| (Finset.mem_filter.mp h).2
end Bilayer.Triplet.Cluster.Stamp
