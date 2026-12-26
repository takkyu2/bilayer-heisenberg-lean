module

public import Bilayer.Interior.Side.Transfer

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Interior.Side
open Adjacent Function Translation Spin Corner Paths


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u v A B r b t : ℝ}

/-! # Positive trace coefficient on every star -/

def gross (z u v A B : ℝ) (d : ℕ) :=
  expense z u v A B d - (adjust u d - rebate u d) * Real.sqrt ((d:ℝ)*(d+2)) +
    correction u d

theorem left (hz : 0 < z) (hz' : 2*z^2+B ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 18*stake z v ≤ A) (hb : 0 ≤ B) {d : ℕ} (hd : d ≤ 4) :
    1/2 ≤ boundary z u A B d - adjust u d - gain v d := by
  have h : 0 ≤ (4:ℝ)-d := sub_nonneg.mpr (by exact_mod_cast hd)
  have hs := stake_nonneg hz hu
  have he := inner_refund hz u (4-d)
  have h₀ : adjust u d ≤ (4-d:ℝ)*(Real.sqrt 3 * u / 8) := by
    have hw := mul_nonneg (Real.sqrt_nonneg 3) hu
    interval_cases d <;> norm_num [adjust,available,received,extra,max_def] <;> linarith only [hw]
  rw [← he] at h₀
  have hg : gain v d ≤ A*(1/(2*z^2)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right ha (by positivity))
    rw [inner_refund hz v 18,gain]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hd' := Nat.cast_nonneg (α:=ℝ) d
    have hf : freeCount d ≤ 7 := by
      unfold freeCount
      have : max (3-(d:ℝ)) 0 ≤ 3 := max_le (by linarith) (by norm_num)
      linarith
    linarith
  apply le_sub_iff_add_le.mpr
  apply le_sub_iff_add_le.mpr
  apply le_trans (add_le_add (add_le_add le_rfl hg) h₀)
  have hpay : -B ≤ (if 2 ≤ d then -B else B) := by split <;> linarith
  unfold boundary press
  field_simp
  nlinarith [sq_nonneg (room z u A d),show (4-d:ℝ)*stake z u + A = room z u A d from rfl]

end Bilayer.Triplet.Cluster.Interior.Side
