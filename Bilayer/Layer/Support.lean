module

public import Bilayer.Layer.Units

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Layer
open Translation Response Bilayer.Order Bilayer.Dynamic Pole
open XY.Square.Bands hiding basis

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {I : Mode n → Rule}
set_option maxHeartbeats 620000

open XY.Square.Bands.Ledger XY.Square.Bands.Spins

def fits (C : Chart) (k r : ℕ) :=
  (List.range 26).all fun i => (List.range 26).all fun j =>
    decide (i ≤ r ∧ j ≤ r) || C k i j == 0

theorem in_box {C : Chart} {r i j : ℕ} (h : fits C k r)
    (hi : i ∈ range 26) (hj : j ∈ range 26) (hc : C k i j ≠ 0) :
    Dynamic.Close r (site (i,j)) := by
  simp only [fits,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨ha,hb⟩ := (h i (mem_range.mp hi) j (mem_range.mp hj)).resolve_right hc
  simp [Dynamic.Close,site,Pauli.Patch.Inside,ha,hb]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem second_box : fits Ledger.Singlet.terms 1 8 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem fourth_box : fits Ledger.Singlet.terms 2 4 := by decide +kernel

theorem val_flat {α : Type} (u : Wave (box n g)) (l : List α) (f : α → Lin) :
    Six.val u (l.flatMap f) = XY.Square.Dots.total l (fun a => Six.val u (f a)) := by
  induction l with
  | nil => simp [XY.Square.Dots.total]
  | cons a l ih =>
    rw [List.flatMap_cons,Six.val_append,ih]
    simp [XY.Square.Dots.total]

def byEven (C : Chart) (k : ℕ) (F : Cell → Lin) :=
  (List.range 26).flatMap fun i => (List.range 26).flatMap fun j =>
    Lin.mul (C k i j) (F (i,j))

theorem val_even (C : Chart) (k : ℕ) (F : Cell → Lin)
    (h : ∀ i ∈ range 26, ∀ j ∈ range 26, C k i j ≠ 0 →
        Six.val u (F (i,j)) = 6912 * input u (2*k) (i,j)) :
    Six.val u (byEven C k F) = 6912 * evenSum C (input u) k := by
  rw [byEven,val_flat,total_range,evenSum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [val_flat,total_range,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [Six.val_mul]
  by_cases hc : C k i j = 0
  · simp [hc]
  rw [h i hi j hj hc,mul_left_comm]

def byOdd (T : Chart) (s k : ℕ) (F : Cell → Lin) :=
  (cells k).flatMap fun z => Lin.mul (price T s z) (F z)

theorem val_odd (T : Chart) (s k : ℕ) (F : Cell → Lin)
    (h : ∀ z ∈ disc k, Six.val u (F z) = 6912 * input u k z) :
    Six.val u (byOdd T s k F) = 6912 * oddSum T (input u) s k := by
  rw [byOdd,val_flat,cell_sum,oddSum,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [Six.val_mul,h z hz,mul_left_comm]

end Bilayer.Layer
