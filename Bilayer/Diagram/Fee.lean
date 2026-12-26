module

public import Bilayer.Diagram.Wing

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # Upper bounds for a finite polynomial in inverse coupling

The units for this checker are q = 5/18 and t = 1/(48g).
The scale for rounding is independent of the coefficients. -/

def unit : ℕ := 1000000000000
def cash (a : ℕ) := (a:ℝ)/unit
def productFee (a b : ℕ) := a*b/unit + 1

theorem unit_pos : (0:ℝ) < unit := by norm_num [unit]
theorem cash_nonneg (a : ℕ) : 0 ≤ cash a := by unfold cash; positivity
theorem cash_mono {a b : ℕ} (h : a ≤ b) : cash a ≤ cash b := by unfold cash; gcongr
@[simp] theorem cash_zero : cash 0 = 0 := by simp [cash]
theorem cash_add (a b : ℕ) : cash (a+b) = cash a + cash b := by simp [cash,add_div]
theorem cash_twice (a : ℕ) : cash (2*a) = 2 * cash a := by simp [cash,mul_div_assoc]

theorem safe_div (a b : ℕ) (h : (0:ℝ)< b) :
    (a:ℝ)/b ≤ (↑(a/b + 1:ℕ):ℝ) := by
  rw [div_le_iff₀ h]
  exact_mod_cast (Nat.lt_div_mul_add (a:=a) (b:=b) (by exact_mod_cast h)).le.trans_eq
    (by ring : a / b * b + b = (a / b + 1)*b)

theorem cash_product (a b : ℕ) : cash a * cash b ≤ cash (productFee a b) := by
  have h := safe_div (a*b) unit unit_pos
  push_cast at h
  unfold productFee cash
  push_cast
  exact (le_of_eq (by ring : (a:ℝ)/unit * (b/unit) = a*b/unit/unit)).trans
    (div_le_div_of_nonneg_right h unit_pos.le)

def entryFee (D j : ℕ) (e : Entry) :=
  (e.1.natAbs * 5^e.2.length * unit)/(D^j * 6^e.2.length) + 1

def batchFee (D j : ℕ) (T : Batch) := (T.map (entryFee D j)).sum

variable {n D j : ℕ} {z t : ℝ}

structure Range (z t : ℝ) (D : ℕ) : Prop where
  pos : 0 < z
  val : q z = 5/18
  denom : 0 < (D:ℝ)
  nonneg : 0 ≤ t
  le : t ≤ 1/D

theorem entry_le (h : Range z t D) (j : ℕ) (e : Entry) :
    t^j * total ((e.1:ℂ) • localNet n z e.2) ≤ cash (entryFee D j e) := by
  have h₀ := h.nonneg
  have h₁ := h.denom
  have h₂ := total_weave h.pos (wrap n) e.2
  rw [h.val,show (3:ℝ)*(5/18)=5/6 by norm_num] at h₂
  rw [localNet,total_smul,Complex.norm_intCast]
  have hu := unit_pos
  have hr := safe_div (e.1.natAbs * 5^e.2.length * unit) (D^j * 6^e.2.length)
    (by push_cast; positivity)
  push_cast only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hr
  calc
    _ ≤ (1/(D:ℝ))^j * ((e.1.natAbs:ℝ) * (5/6:ℝ)^e.2.length) := by
      rw [Nat.cast_natAbs,Int.cast_abs]
      gcongr
      · exact mul_nonneg (abs_nonneg _) (total_nonneg _)
      · exact h.le
    _ = ((e.1.natAbs:ℝ) * 5^e.2.length * unit / ((D:ℝ)^j * 6^e.2.length)) / unit := by
      rw [div_pow,div_pow]
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right hr hu.le

theorem batch_le (h : Range z t D) (j : ℕ) (T : Batch) :
    t^j * total (read n z T) ≤ cash (batchFee D j T) := by
  have ht := h.nonneg
  induction T with
  | nil => simp [batchFee]
  | cons e T ih =>
    rw [batchFee,List.map_cons,List.sum_cons,← batchFee,cash_add,read_cons]
    exact (mul_le_mul_of_nonneg_left (total_add _ _) (by positivity : 0 ≤ t^j)).trans
      (by rw [mul_add]; exact add_le_add (entry_le h j e) ih)

end Bilayer.Triplet.Cluster.Diagram
