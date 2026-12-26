module

public import Bilayer.Compact.Criterion

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Weighted
open Function Translation Compact

/-! # Charging a matching at rational pair weight and inverse coupling

Here `P/Q` controls each pair of triplet legs, and `N/D` bounds the
power-series parameter. Both can be changed without redoing the
translation, cancellation or coefficient checks.
-/

structure Units where
  P : ℕ
  Q : ℕ
  N : ℕ
  D : ℕ

def Units.limit (s : Units) : ℝ := s.N / (s.D:ℝ)
def Units.share (s : Units) : ℝ := s.P / (s.Q:ℝ)

structure Domain (s : Units) (z t : ℝ) : Prop where
  pos : 0 < z
  val : 3*q z = s.share
  p : 0 < (s.P:ℝ)
  qpos : 0 < (s.Q:ℝ)
  denom : 0 < (s.D:ℝ)
  nonneg : 0 ≤ t
  le : t ≤ s.limit

def charge (s : Units) (j : ℕ) (e : Row) : ℕ :=
  (e.1.natAbs * s.P^e.2.length * s.N^j * unit) / (s.D^j * s.Q^e.2.length) + 1

def amount (s : Units) (j : ℕ) (T : Rows) := (T.map (charge s j)).sum

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}

theorem charge_le (h : Domain s z t) (j : ℕ) (e : Row) :
    t^j * total ((e.1:ℂ) • localVal n z e.2) ≤ cash (charge s j e) := by
  have h₀ := h.nonneg
  have h₁ := h.denom
  have h₂ := total_weave h.pos (wrap n) (Compact.decode e.2)
  rw [h.val,show (Compact.decode e.2).length = e.2.length by simp [Compact.decode]] at h₂
  rw [localVal,localNet,total_smul,Complex.norm_intCast]
  have hu := unit_pos
  have hp := h.qpos
  have hr := safe_div (e.1.natAbs * s.P^e.2.length * s.N^j * unit) (s.D^j * s.Q^e.2.length)
    (by push_cast; positivity)
  push_cast only [Nat.cast_mul,Nat.cast_pow] at hr
  calc
    _ ≤ s.limit^j * ((e.1.natAbs:ℝ) * s.share^e.2.length) := by
      rw [Nat.cast_natAbs,Int.cast_abs]
      gcongr
      · exact mul_nonneg (abs_nonneg _) (total_nonneg _)
      · exact pow_nonneg (h₀.trans h.le) _
      · exact h.le
    _ = ((e.1.natAbs:ℝ) * s.P^e.2.length * s.N^j * unit / ((s.D:ℝ)^j * s.Q^e.2.length)) / unit := by
      unfold Units.limit Units.share
      rw [div_pow,div_pow]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hr hu.le

theorem amount_le (h : Domain s z t) (j : ℕ) (T : Rows) :
    t^j * total (value n z T) ≤ cash (amount s j T) := by
  have ht := h.nonneg
  induction T with
  | nil => simp [amount,value,table]
  | cons e T ih =>
    rw [amount,List.map_cons,List.sum_cons,← amount,cash_add,value_cons]
    exact (mul_le_mul_of_nonneg_left (total_add _ _) (by positivity : 0 ≤ t^j)).trans
      (by rw [mul_add]; exact add_le_add (charge_le h j e) ih)

theorem cash_ratio (k a b : ℕ) (hb : 0 < (b:ℝ)) :
    (a:ℝ)/b * cash k ≤ cash (a*k/b+1) := by
  have hs := safe_div (a*k) b hb
  rw [Nat.cast_mul] at hs
  exact (le_of_eq (by unfold cash; ring : (a:ℝ)/b * cash k = (a*(k:ℝ)/b) / unit)).trans
    (div_le_div_of_nonneg_right hs unit_pos.le)

end Bilayer.Triplet.Cluster.Diagram.Weighted
