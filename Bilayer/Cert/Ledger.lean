module

public import Bilayer.Cert.Totals

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Cert
open Bilayer.Order

variable {n j : ℕ}


namespace Row
variable {q : Row}

/-- Strict comparison leaves room to remove one point of the grid. -/
def checkU (q : Row) (a : ℤ) : Bool :=
  decide (1000000 * raw 0 q.plus + 1285765 * q.k * 4^q.plus.length <
    1000000 * a * 4^q.plus.length)

def checkT (q : Row) (a : ℤ) : Bool :=
  decide (100000 * (4 * raw 0 q.plus + raw 1 q.plus) + 161344 * q.k * 4^(q.plus.length+1) <
    100000 * a * 4^(q.plus.length+1))

def checkN (q : Row) (a : ℤ) : Bool :=
  decide (raw 0 q.minus ≤ a * 4^q.minus.length)

theorem checkU_lt {a : ℤ} (h : q.checkU a) :
    integral 0 q.plus / unit + val q.k * (1285765/1000000) < val a := by
  have he : 1000000 * (raw 0 q.plus:ℝ) + 1285765 * q.k * 4^q.plus.length <
      1000000 * (a:ℝ) * 4^q.plus.length := by
    rw [checkU,decide_eq_true_eq] at h
    exact_mod_cast h
  unfold integral val
  rw [zero_add]
  field_simp [unit_pos]
  rw [div_lt_div_iff_of_pos_right unit_pos]
  linarith

theorem checkT_lt {a : ℤ} (h : q.checkT a) :
    (integral 0 q.plus + integral 1 q.plus) / unit + val q.k * (161344/100000) < val a := by
  have he : 100000 * (4 * (raw 0 q.plus:ℝ) + raw 1 q.plus) + 161344 * q.k * 4^(q.plus.length+1) <
      100000 * (a:ℝ) * 4^(q.plus.length+1) := by
    rw [checkT,decide_eq_true_eq] at h
    exact_mod_cast h
  unfold integral val
  rw [zero_add,add_comm 1,pow_succ]
  rw [pow_succ] at he
  field_simp [unit_pos]
  rw [div_lt_div_iff_of_pos_right unit_pos]
  linarith

theorem checkN_le {a : ℤ} (h : q.checkN a) :
    integral 0 q.minus / unit ≤ val a := by
  have he : (raw 0 q.minus:ℝ) ≤ (a:ℝ) * 4^q.minus.length := by
    rw [checkN,decide_eq_true_eq] at h
    exact_mod_cast h
  unfold integral val
  rw [zero_add,div_le_div_iff_of_pos_right unit_pos,div_le_iff₀ (by positivity)]
  exact he

def incl (q : Row) (z : ℝ) := poly q.plus z + val q.k * pole z
def excl (q : Row) (z : ℝ) := if z = 1 then 0 else q.incl z

theorem grid_tendsto : Tendsto grid atTop atTop := by
  apply tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
  intro n
  rw [grid_eq,side]
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

theorem remove {a b : ℝ} (f : ℝ → ℝ) (hab : a < b)
    (h : ∀ᶠ n in atTop, (∑ k : Rung n, f (gamma k)) ≤ grid n * a) :
    ∀ᶠ n in atTop, (∑ k : Rung n, if gamma k = 1 then 0 else f (gamma k)) ≤ grid n * b := by
  filter_upwards [h,grid_tendsto.eventually (eventually_ge_atTop ((-f 1)/(b-a)))] with n hn he
  have ht : -f 1 ≤ grid n * (b-a) := (div_le_iff₀ (sub_pos.mpr hab)).mp he
  rw [← add_sum_erase _ _ (mem_univ 0),gamma_zero,ite_eq_left rfl,zero_add]
  rw [← add_sum_erase _ _ (mem_univ 0),gamma_zero] at hn
  apply le_trans (le_of_eq (sum_congr rfl (g:=fun k : Rung n => f (gamma k))
    (fun k hk => ite_eq_right (gamma_lt (mem_erase.mp hk).1).ne)))
  linarith

theorem sumU (hk : 0 ≤ val q.k) {a : ℤ} (h : q.checkU a) :
    ∀ᶠ n in atTop, (∑ k : Rung n, q.excl (gamma k)) ≤ grid n * val a := by
  apply remove q.incl (checkU_lt h)
  filter_upwards [large_side q.plus.length,pole_sum] with n hn he
  simp only [incl,sum_add_distrib,← mul_sum,poly_plain _ hn]
  linarith [mul_le_mul_of_nonneg_left he hk]

theorem sumT (hk : 0 ≤ val q.k) {a : ℤ} (h : q.checkT a) :
    ∀ᶠ n in atTop, (∑ k : Rung n, (1+gamma k) * q.excl (gamma k)) ≤ grid n * val a := by
  have he : ∀ z : ℝ, (1+z) * q.excl z = if z = 1 then 0 else (1+z) * q.incl z :=
    fun z => by simp [excl,mul_ite]
  simp only [he]
  apply remove (fun z => (1+z)*q.incl z) (checkT_lt h)
  filter_upwards [large_side (1+q.plus.length),pole_linear] with n hn hh
  simp only [incl,mul_add,sum_add_distrib,poly_linear _ hn]
  simp_rw [mul_left_comm (1+gamma _) (val q.k)]
  rw [← mul_sum]
  linarith [mul_le_mul_of_nonneg_left hh hk]

theorem sumN {a : ℤ} (h : q.checkN a) :
    ∀ᶠ n in atTop, (∑ k : Rung n, poly q.minus (-gamma k)) ≤ grid n * val a := by
  filter_upwards [large_side q.minus.length] with n hn
  have he := poly_total q.minus (s:=-1) (.inr rfl) hn
  simp only [neg_one_mul] at he
  rw [he]
  exact mul_le_mul_of_nonneg_left (checkN_le h) (grid_pos _).le

end Row
end Bilayer.Cert
