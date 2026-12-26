module

public import Bilayer.Contour.Column.Cover

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Stamp.Packets.Folio
open Diagram Diagram.Compact Diagram.Weighted

/-! Separate the permutation, the Gram sums and pruning, and the final sums.
The witnesses are compared entry by entry. No bounds depend on a sorting key. -/

abbrev Bill := ℕ × List ℕ

def blocks (l : List (List ℕ)) : List Rows :=
  l.map fun w => w.map fromCode

def same : List Rows → List Rows → Bool
  | [], [] => true
  | e::T, f::U => eqRows e f && same T U
  | _, _ => false

theorem identified {T U : List Rows} (h : same T U) : T = U := by
  induction T generalizing U with
  | nil => cases U <;> simp_all [same]
  | cons e T ih =>
    cases U with
    | nil => simp [same] at h
    | cons f U =>
      simp only [same,Bool.and_eq_true,eqRows_iff] at h
      rw [h.1,ih h.2]

def charge (s : Weighted.Units) (j : ℕ) (L K : List ℕ) (e : Rows) : Bill :=
  (Loops.fee s j e, picks L K e)

def agree (s : Weighted.Units) (j : ℕ) (L K : List ℕ) : List Rows → List Bill → Bool
  | [], [] => true
  | e::T, f::U =>
      Nat.beq (Loops.fee s j e) f.1 && Loops.equal (picks L K e) f.2 && agree s j L K T U
  | _, _ => false

theorem list_eq {m n : List ℕ} (h : Loops.equal m n) : m = n := by
  induction m generalizing n with
  | nil => cases n <;> simp_all [Loops.equal]
  | cons x m ih =>
    cases n with
    | nil => simp [Loops.equal] at h
    | cons y n =>
      simp only [Loops.equal,Bool.and_eq_true,Nat.beq_eq] at h
      rw [h.1,ih h.2]

variable {s : Weighted.Units} {j : ℕ} {L K : List ℕ}
variable {T U : List Rows} {a b : List Bill}

theorem matched (h : agree s j L K T a) : T.map (charge s j L K) = a := by
  induction T generalizing a with
  | nil => cases a <;> simp_all [agree]
  | cons e T ih =>
    cases a with
    | nil => simp [agree] at h
    | cons f a =>
      simp only [agree,Bool.and_eq_true,Nat.beq_eq] at h
      rw [List.map_cons,ih h.2,charge,h.1.1,list_eq h.1.2]

theorem append (h : T.map (charge s j L K) = a) (h' : U.map (charge s j L K) = b) :
    (T ++ U).map (charge s j L K) = a ++ b := by
  rw [List.map_append,h,h']

def credit (a : List Bill) (k : ℕ) :=
  (a.map fun e => if e.2.contains k then e.1 / e.2.length else 0).sum

def passes (L K : List ℕ) (a : List Bill) (v : Rates) :=
  Nat.ble ((a.map Prod.fst).sum + missed v.first (credit a) L + missed v.second (credit a) K)
    v.ceiling

theorem certified {v : Rates} (hi : same T U) (hc : U.map (charge s j L K) = a)
    (hb : passes L K a v) : checkTerms s j L K T v := by
  rw [identified hi]
  subst a
  have he : credit (U.map (charge s j L K)) = saved s j L K U := by
    funext k
    rw [credit,List.map_map]
    rfl
  rw [passes,he,List.map_map] at hb
  exact hb

end Bilayer.Triplet.Cluster.Stamp.Packets.Folio
