module

public import Bilayer.Adjacent.Paid
public import Bilayer.Adjacent.Open

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Adjacent
open Function Translation Spin Corner Paths


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u v A B r b t : ℝ}

/-! # Positive trace coefficient on every star -/

def cost (z u v A B : ℝ) (d : ℕ) :=
  Paths.reduced z u v A B d - (4-(d:ℝ))*freeGain z u A B d -
    (closePrice z u A B d - traceCap z u A B d)*Real.sqrt ((d:ℝ)*(d+2))

theorem trace_left (hz : 0 < z) (hz' : 2*z^2+B ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 18*stake z v ≤ A) (hb : 0 ≤ B) {d : ℕ} (hd : d ≤ 4) :
    1/2 ≤ traceCap z u A B d - rebate u d - gain v d := by
  have h : 0 ≤ (4:ℝ)-d := sub_nonneg.mpr (by exact_mod_cast hd)
  have hs := stake_nonneg hz hu
  have he := inner_refund hz u (4-d)
  have h₀ : rebate u d ≤ (4-d:ℝ)*(Real.sqrt 3 * u / 8) := by
    unfold rebate unitCost
    refine mul_le_mul (max_le (by linarith) h) ?_ (by positivity) h
    nlinarith only [mul_nonneg (Real.sqrt_nonneg 3) hu]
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
  unfold traceCap closePrice loadPair
  field_simp
  nlinarith [sq_nonneg (room z u A d),show (4-d:ℝ)*stake z u + A = room z u A d from rfl]

end Bilayer.Triplet.Cluster.Adjacent
