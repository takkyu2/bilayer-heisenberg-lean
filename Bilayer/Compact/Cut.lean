module

public import Bilayer.Compact.Move

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Compact
open Function Translation

variable {w v : Pairs} {c : Chart} {n : ℕ} {z : ℝ}

/-! # Testing for repeated sites and evaluating an open trace -/

def contains (r : ℕ) (w : Pairs) := (sites w).any (Nat.beq r)
def distinct : List ℕ → Bool
  | [] => true
  | a :: l => !(l.any (Nat.beq a)) && distinct l

theorem has_iff (r : ℕ) (xs : List ℕ) : xs.any (Nat.beq r) ↔ r ∈ xs := by
  simp [List.any_eq_true,Nat.beq_eq]

theorem contains_iff (r : ℕ) (w : Pairs) : contains r w ↔ pt r ∈ ends (decode w) := by
  rw [contains,has_iff,ends_mem]

theorem distinct_iff (l : List ℕ) : distinct l ↔ l.Nodup := by
  induction l with
  | nil => simp [distinct]
  | cons a l ih =>
    rw [distinct,Bool.and_eq_true,ih,List.nodup_cons,Bool.not_eq_true']
    exact and_congr (Bool.eq_false_iff.trans (not_congr (has_iff a l))) Iff.rfl

theorem distinct_net (w : Pairs) : distinct (sites w) ↔ (ends (decode w)).Nodup := by
  rw [distinct_iff,ends_decode,List.nodup_map_iff pt_inj]

def cut (a : ℕ) : Pairs → Option (ℕ × Pairs)
  | [] => none
  | p::w =>
    if Nat.beq a p.1 then some (p.2,w)
    else if Nat.beq a p.2 then some (p.1,w)
    else (cut a w).map fun q => (q.1,p::q.2)

theorem cut_eq (a : ℕ) (w : Pairs) :
    pluck (pt a) (decode w) = (cut a w).map (Prod.map pt decode) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [show decode (p::w) = (pt p.1,pt p.2)::decode w from rfl,pluck,cut,ih]
    simp only [pt_inj.eq_iff,Nat.beq_eq]
    split_ifs <;> try rfl
    cases cut a w <;> rfl

def join (w : Pairs) : ℕ × Pairs :=
  if distinct (sites w) then
    match cut origin w with
    | none => (0,[])
    | some (a,v) =>
      if Nat.beq a right then (3,v) else
      match cut right v with
      | none => (0,[])
      | some (b,s) => (1,(a,b)::s)
  else (0,[])

theorem join_eq (w : Pairs) : splice (decode w) = Prod.map id decode (join w) := by
  simp only [splice,join,distinct_net,← pt_origin,cut_eq]
  split
  · cases he : cut origin w with
    | none => rfl
    | some e =>
      rcases e with ⟨a,v⟩
      simp only [Option.map_some,Prod.map,← pt_right,pt_inj.eq_iff,Nat.beq_eq]
      split
      · rfl
      rw [cut_eq]
      cases cut right v with
      | none => rfl
      | some y => cases y; rfl
  rfl

def transposePoint (a : ℕ) := if Nat.beq a origin then right else
  if Nat.beq a right then origin else a

theorem decode_cross (w : Pairs) : decode (change transposePoint w) =
    relabel (Equiv.swap 0 east) (decode w) := by
  apply decode_change
  intro a _
  by_cases h : a = origin
  · rw [h]; simp [transposePoint,pt_origin,pt_right]
  by_cases h' : a = right
  · rw [h']; simp [transposePoint,pt_origin,pt_right,origin,right]
  rw [transposePoint,ite_eq_right (by simpa [Nat.beq_eq] using h),
    ite_eq_right (by simpa [Nat.beq_eq] using h'),Equiv.swap_apply_of_ne_of_ne]
  · rw [← pt_origin]; exact fun e => h (pt_inj e)
  rw [← pt_right]; exact fun e => h' (pt_inj e)

end Bilayer.Triplet.Cluster.Diagram.Compact
