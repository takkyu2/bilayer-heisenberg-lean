module

public import Bilayer.Compact.Cut

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Compact
open Function Translation

variable {w v : Pairs} {c : Chart} {n : ℕ} {z : ℝ}

/-! # Operations on compact integer tables -/

abbrev Row := ℤ × Pairs
abbrev Rows := List Row

def castRow (e : Row) : Entry := (e.1, decode e.2)
def table (T : Rows) : Batch := T.map castRow
def scale (k : ℤ) (T : Rows) : Rows := T.map fun e => (k*e.1,e.2)
def switch (T : Rows) : Rows := T.map fun e => (e.1,change transposePoint e.2)
def contract (T : Rows) : Rows :=
  T.map fun e => let q := join e.2; (e.1*q.1,q.2)
def tensor (T U : Rows) : Rows :=
  T.flatMap fun e => U.map fun f => (e.1*f.1,e.2++f.2)
def legs (T : Rows) : Rows := T.map fun e => (2*(e.2.length:ℤ)*e.1,e.2)

theorem table_append (T U : Rows) : table (T++U) = table T ++ table U := List.map_append

theorem table_scale (k : ℤ) (T : Rows) : table (scale k T) = times k (table T) := by
  simp [table,scale,times,comp_def,castRow]

theorem table_switch (T : Rows) : table (switch T) = crossed (table T) := by
  simp [table,switch,crossed,comp_def,castRow,decode_cross]

theorem table_contract (T : Rows) : table (contract T) = contraction (table T) := by
  simp [table,contract,contraction,comp_def,castRow,join_eq]

theorem table_tensor (T U : Rows) : table (tensor T U) = binary (table T) (table U) := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    rw [tensor,List.flatMap_cons,← tensor,table_append,ih]
    simp [binary,table,comp_def,castRow,decode_append]

theorem table_legs (T : Rows) : table (legs T) = colour (table T) := by
  simp [table,legs,colour,comp_def,castRow,decode]

def safeRows (c : Chart) (T : Rows) := T.all fun e => sound c e.2
def allHave (p : ℕ) (T : Rows) := T.all fun e => contains p e.2
def allMiss (p : ℕ) (T : Rows) := T.all fun e => !(contains p e.2)

variable {T U : Rows}

theorem usable_table (h : safeRows c T) : usable c (table T) := by
  rw [usable_iff]
  intro e he
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
  exact ok_decode (List.all_eq_true.mp h d hd)

theorem occupied_table {p : ℕ} (h : allHave p T) : occupied (pt p) (table T) := by
  rw [occupied_iff]
  intro e he
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
  exact (contains_iff p d.2).mp (List.all_eq_true.mp h d hd)

theorem avoids_table {p : ℕ} (h : allMiss p T) : avoids (pt p) (table T) := by
  rw [avoids_iff]
  intro e he
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
  have hw : (!contains p d.2) = true := List.all_eq_true.mp h d hd
  rw [Bool.not_eq_true',Bool.eq_false_iff] at hw
  exact fun h₀ => hw ((contains_iff p d.2).mpr h₀)

def massFee (D j : ℕ) (e : Row) :=
  e.1.natAbs * 5^e.2.length * unit / (D^j * 6^e.2.length) + 1

def rowsFee (D j : ℕ) (T : Rows) := (T.map (massFee D j)).sum

theorem fee_eq (D j : ℕ) (T : Rows) : rowsFee D j T = batchFee D j (table T) := by
  rw [rowsFee,batchFee,table,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  simp [massFee,entryFee,castRow,decode]

end Bilayer.Triplet.Cluster.Diagram.Compact
