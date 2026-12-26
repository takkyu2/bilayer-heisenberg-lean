module

public import Bilayer.Compact.Gather

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Compact
open Function Translation

variable {w v : Pairs} {c : Chart} {n : ℕ} {z : ℝ}

/-! # Incidence at either endpoint, with multiplicities -/

def shifts (c : Chart) (r : ℕ) (w : Pairs) := (sites w).map fun p => change (move c r p) w

def handles (c : Chart) (r : ℕ) (w : Pairs) := shifts c r w ++ shifts c r (change turn w)

def allowed (r : ℕ) (w : Pairs) := (sites w).all fun p => (sites w).all (movable r p)

def placed (r : ℕ) (w : Pairs) := valid w && allowed r w && allowed r (change turn w)

def mark (c : Chart) (r : ℕ) (T : Rows) : Rows :=
  T.flatMap fun e => (handles c r e.2).map fun w => (e.1,w)

def excludes (r : ℕ) (T : Rows) := T.filter fun e => !contains r e.2
def includes (r : ℕ) (T : Rows) := T.filter fun e => contains r e.2

variable {r : ℕ} {T : Rows}

theorem shifts_eq (hc : limited c) (h : allowed r w) :
    (shifts c r w).map decode = (rooted (pt r) (decode w)).map (small c) := by
  rw [shifts,rooted,ends_decode,List.map_map,List.map_map,List.map_map]
  apply List.map_congr_left
  intro p hp
  exact decode_move hc (List.all_eq_true.mp h p hp)

theorem handles_eq (hc : limited c) (h : placed r w) :
    (handles c r w).map decode = roots c (pt r) (decode w) := by
  simp only [placed,Bool.and_eq_true] at h
  rw [handles,roots,List.map_append,List.map_append,shifts_eq hc h.1.2,
    shifts_eq hc h.2,decode_turn h.1.1]

theorem mark_eq (hc : limited c) (h : T.all fun e => placed r e.2) :
    table (mark c r T) = marked c (pt r) (table T) := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    rw [mark,List.flatMap_cons,← mark,table_append,ih h.2]
    rw [show table (e::T) = (e.1,decode e.2)::table T from rfl]
    simp [table,comp_def,castRow,marked,← handles_eq hc h.1]

theorem excludes_eq (r : ℕ) (T : Rows) : table (excludes r T) = outside (pt r) (table T) := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    rw [excludes,List.filter_cons,← excludes,show table (e::T) = (e.1,decode e.2)::table T from rfl,
      outside,List.filter_cons,← outside]
    by_cases h : contains r e.2
    · have h₁ := (contains_iff ..).mp h
      simp [h,h₁,ih]
    have h₁ := mt (contains_iff r e.2).mpr h
    simp [Bool.eq_false_iff.mpr h,h₁,show ∀ U, table (e::U) = (e.1,decode e.2)::table U from fun _ => rfl,ih]

theorem includes_eq (r : ℕ) (T : Rows) : table (includes r T) = inside (pt r) (table T) := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    rw [includes,List.filter_cons,← includes,show table (e::T) = (e.1,decode e.2)::table T from rfl,
      inside,List.filter_cons,← inside]
    by_cases h : contains r e.2
    · have h₁ := (contains_iff ..).mp h
      simp [h,h₁,show ∀ U, table (e::U) = (e.1,decode e.2)::table U from fun _ => rfl,ih]
    have h₁ := mt (contains_iff r e.2).mpr h
    simp [Bool.eq_false_iff.mpr h,h₁,ih]

end Bilayer.Triplet.Cluster.Diagram.Compact
