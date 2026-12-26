module

public import Bilayer.Compact.Merge

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Compact
open Function Translation

variable {X Y Z V W : Parts} {c : Chart} {n D m : ℕ} {z t g : ℝ}

/-! # Split a low-degree coefficient into separately certified subexpressions -/

def blocks (V W : Parts) (j : ℕ) : List Rows :=
  legs (select (j+1) V) :: ((W.filter fun a => Nat.beq a.deg j).map fun a => scale 24 a.rows)

theorem flatten_blocks (V W : Parts) (j : ℕ) :
    (blocks V W j).flatten = low V W j := by
  rw [blocks,List.flatten_cons,low]
  congr 1
  induction W with
  | nil => rfl
  | cons a W ih =>
    rw [List.filter_cons,select,List.flatMap_cons,← select]
    split
    · rw [List.map_cons,List.flatten_cons,ih]
      exact List.map_append.symm
    exact ih

def Represents (c : Chart) (B : List Rows) (T : Rows) : Prop :=
  ∀ {n}, c.Fits n → limited c → ∀ {z}, 0 < z →
    stripVac (copies n (value n z T)) = stripVac (copies n (value n z B.flatten))

variable {B : List Rows} {T U W₀ : Rows}

theorem Represents.leaf (p : List ℕ)
    (h : eqRows (shifted c p B.flatten) T) : Represents c B T := by
  rw [← (eqRows_iff _ _).mp h]
  intro n hc hs z hz
  exact shifted_eq hc hs hz _ _

theorem value_append (n : ℕ) (z : ℝ) (T U : Rows) :
    value n z (T++U) = value n z T + value n z U := by
  simp only [value,table_append,read,List.map_append,List.sum_append]

theorem Represents.split (k : ℕ) (ha : Represents c (B.take k) T)
    (hb : Represents c (B.drop k) U) (h : eqRows (merge T U) W₀) : Represents c B W₀ := by
  intro n hc hs z hz
  rw [← (eqRows_iff _ _).mp h,value_merge,value_append,map_add,map_add,ha hc hs hz,hb hc hs hz,
    ← map_add,← map_add,← value_append,← List.flatten_append,List.take_append_drop]

def LowBound (c : Chart) (D : ℕ) (V W : Parts) (j f : ℕ) :=
  ∃ T, Represents c (blocks V W j) T ∧ rowsFee D j T ≤ f

theorem LowBound.direct {j f : ℕ} {p : List ℕ} (h : costAt D c V W j p ≤ f) :
    LowBound c D V W j f := by
  refine ⟨_,?_,h⟩
  intro n hc hs z hz
  rw [flatten_blocks]
  exact shifted_eq hc hs hz _ _

theorem LowBound.bound {j f : ℕ} (hs : limited c) (hc : c.Fits n) (hr : Range z t D)
    (h : LowBound c D V W j f) :
    total (chunk n z t (expand V) (expand W) j) ≤
    (Fintype.card (Rung n) : ℝ) * (2 * cash f) := by
  obtain ⟨T,hT,hf⟩ := h
  have he := hT hc hs hr.pos
  rw [flatten_blocks] at he
  simp only [value,low_eq] at he
  rw [chunk,← he,← map_smul,← map_smul]
  rw [fee_eq] at hf
  have hv := valid_measure hr n j (table T)
  rw [val_measure] at hv
  exact (total_strip _).trans ((total_copies _).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv.trans (cash_mono hf))
      (by norm_num)) (by positivity)))

end Bilayer.Triplet.Cluster.Diagram.Compact
