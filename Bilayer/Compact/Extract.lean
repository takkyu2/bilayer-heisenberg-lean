module

public import Bilayer.Compact.Route

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Compact
open Function Translation

variable {X Y Z V W : Parts} {c : Chart} {n D m : ℕ} {z t g : ℝ}

/-! # Separating the low-degree terms -/

def select (j : ℕ) (V : Parts) : Rows :=
  V.flatMap fun a => if Nat.beq a.deg j then a.rows else []

def size (V : Parts) := (V.map Part.cost).sum

def upper (m : ℕ) (V : Parts) := V.filter fun a => Nat.ble (m+1) a.deg

def bounded (m : ℕ) (V : Parts) := V.all fun a => Nat.ble 1 a.deg && Nat.ble a.deg (m+1)

def low (V W : Parts) (j : ℕ) : Rows := legs (select (j+1) V) ++ scale 24 (select j W)

def costAt (D : ℕ) (c : Chart) (V W : Parts) (j : ℕ) (h : List ℕ) :=
  rowsFee D j (shifted c h (low V W j))

theorem table_select (j : ℕ) (V : Parts) : table (select j V) = terms j (expand V) := by
  induction V with
  | nil => rfl
  | cons a V ih =>
    rw [select,List.flatMap_cons,← select,table_append,ih]
    conv_rhs => rw [expand,List.map_cons,terms,List.flatMap_cons]
    by_cases h : a.deg = j
    · rw [ite_eq_left (Nat.beq_eq.mpr h),ite_eq_left (show (layer a).degree = j from h)]
      rfl
    rw [ite_eq_right (mt Nat.beq_eq.mp h),ite_eq_right (show (layer a).degree ≠ j from h)]
    rfl

theorem size_expand (V : Parts) : size V = billSum (expand V) := by
  rw [size,billSum,expand,List.map_map]
  rfl

theorem expand_upper (m : ℕ) (V : Parts) : expand (upper m V) = above m (expand V) := by
  induction V with
  | nil => rfl
  | cons a V ih =>
    rw [upper,List.filter_cons,← upper,show expand (a::V) = layer a :: expand V from rfl,
      above,List.filter_cons,← above]
    by_cases h : m < a.deg
    · rw [ite_eq_left (Nat.ble_eq.mpr h),ite_eq_left (decide_eq_true (show m < (layer a).degree from h))]
      exact congrArg (List.cons _) ih
    rw [ite_eq_right (mt Nat.ble_eq.mp h)]
    split
    next e => exact (h (of_decide_eq_true e)).elim
    exact ih

theorem within_expand (h : bounded m V) : within m (expand V) := by
  simp only [within,expand,List.all_eq_true,List.forall_mem_map,decide_eq_true_eq]
  intro a ha
  have he := List.all_eq_true.mp h a ha
  simp only [Bool.and_eq_true,Nat.ble_eq] at he
  exact he

theorem low_eq (j : ℕ) (V W : Parts) :
    table (low V W j) = colour (terms (j+1) (expand V)) ++ times 24 (terms j (expand W)) := by
  rw [low,table_append,table_legs,table_scale,table_select,table_select]

theorem chunk_cost (hs : limited c) (hc : c.Fits n) (hr : Range z t D)
    (V W : Parts) (j : ℕ) (h : List ℕ) :
    total (chunk n z t (expand V) (expand W) j) ≤
    (Fintype.card (Rung n) : ℝ) * (2 * cash (costAt D c V W j h)) := by
  have he := shifted_eq hc hs hr.pos (low V W j) h
  simp only [value,low_eq] at he
  rw [chunk,← he,← map_smul,← map_smul,costAt,fee_eq]
  have hv := valid_measure hr n j (table (shifted c h (low V W j)))
  rw [val_measure] at hv
  exact (total_strip _).trans ((total_copies _).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by norm_num)) (by positivity)))

end Bilayer.Triplet.Cluster.Diagram.Compact
