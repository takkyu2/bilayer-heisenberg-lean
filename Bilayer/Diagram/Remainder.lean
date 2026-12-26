module

public import Bilayer.Diagram.Extract

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # The residual of an arbitrary supplied finite centre

With t = 1/(48g), the two contributions to 48 times the residual
are the degree shift of the centre and 24 times the edge expression.
They are gathered *together* before the triangle inequality. -/

def cumulative (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => cumulative f k + f k

def combined (c : Chart) (A H : Series) (j : ℕ) : Batch :=
  collect c (discard (colour (terms (j+1) A) ++ times 24 (terms j H)))

def feeAt (D : ℕ) (c : Chart) (A H : Series) (j : ℕ) :=
  batchFee D j (combined c A H j)

def remainderFee (D m : ℕ) (c : Chart) (A H : Series) :=
  cumulative (feeAt D c A H) (m+1) + 24 * billSum (above m H)

def centre (n : ℕ) (z t : ℝ) (A : Series) := copies n (calcSum n z t A)
def chunk (n : ℕ) (z t : ℝ) (A H : Series) (j : ℕ) :=
  (t:ℂ)^j • stripVac (copies n (read n z
    (colour (terms (j+1) A) ++ times 24 (terms j H))))

variable {n D m : ℕ} {g z t : ℝ} {c : Chart} {A H : Series}

theorem cum_eq (f : ℕ → ℕ) (m : ℕ) : cash (cumulative f m) = ∑ j ∈ range m, cash (f j) := by
  induction m with
  | zero => simp [cumulative]
  | succ m ih => rw [cumulative,cash_add,ih,sum_range_succ]

theorem chunk_le (hr : Range z t D) (hc : c.Fits n) (A H : Series) (j : ℕ) :
    total (chunk n z t A H j) ≤
    (Fintype.card (Rung n) : ℝ) * (2 * cash (feeAt D c A H j)) := by
  rw [chunk,← strip_collect hc hr.pos,← map_smul,← map_smul]
  have h := valid_measure hr n j (combined c A H j)
  rw [val_measure] at h
  exact (total_strip _).trans ((total_copies _).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num)) (by positivity)))

theorem expansion (ht : 0 < t) (n : ℕ) (z : ℝ) (A H : Series)
    (hm : ∀ a ∈ A, 0 < a.degree ∧ a.degree ≤ m + 1) :
    stripVac ((t:ℂ)⁻¹ • number (centre n z t A) + (24:ℂ) • copies n (calcSum n z t H)) =
      (∑ j ∈ range (m+1), chunk n z t A H j) +
        (24:ℂ) • stripVac (copies n (calcSum n z t (above m H))) := by
  rw [centre,copies_number,← map_smul,inverse_degree n z ht A m hm,split_degree n z t H m,
    map_add (copies n),smul_add,← add_assoc,map_add,map_smul]
  congr 1
  simp only [chunk,read_append,read_times,map_add,map_sum,map_smul,smul_sum,smul_add,
    sum_add_distrib,Int.cast_ofNat]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [smul_comm]

theorem residual_le (hr : Range z t D) (hc : c.Fits n)
    (ht : 0 < t) (hg : t⁻¹ = 48*g)
    (hm : ∀ a ∈ A, 0 < a.degree ∧ a.degree ≤ m+1)
    (hv : Valid n z t H)
    (he : copies n (calcSum n z t H) = (2:ℂ) • vacuumColumn z (centre n z t A)) :
    total (residual g z (centre n z t A)) ≤
      (Fintype.card (Rung n):ℝ) * (cash (remainderFee D m c A H)/24) := by
  have h₁ := expansion ht n z A H hm
  rw [he,← Complex.ofReal_inv,hg,Complex.ofReal_mul,Complex.ofReal_ofNat,
    mul_smul,smul_smul (24:ℂ) (2:ℂ),show (24:ℂ)*2 = 48 by norm_num,← smul_add, map_smul] at h₁
  have h₂ := congrArg total h₁
  rw [total_smul,Complex.norm_ofNat] at h₂
  have h₃ := (total_sum _ _).trans (sum_le_sum (s:=range (m+1)) fun j _ => chunk_le hr hc A H j)
  simp only [← mul_sum,← cum_eq] at h₃
  have h₄ := ((total_strip _).trans (total_copies _)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv.above' m).total_le
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity : (0:ℝ) ≤ Fintype.card (Rung n)))
  have h₅ := h₂.le.trans (total_add _ _)
  rw [total_smul,Complex.norm_ofNat] at h₅
  have hh (a : ℕ) : cash (24*a) = 24*cash a := by simp [cash,mul_div_assoc]
  rw [residual,remainderFee,cash_add,hh]
  linarith only [h₃,h₄,h₅]

end Bilayer.Triplet.Cluster.Diagram
