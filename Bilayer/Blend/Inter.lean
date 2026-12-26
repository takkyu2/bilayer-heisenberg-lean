module

public import Bilayer.Stamp.Scale
public import Bilayer.Overlap.Error

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Blend
open Function Translation Compact Weighted Slices Overlap Stamp

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {L : Records} {T U : Rows} {R : ℕ → Rows}

/-! # A norm estimate from bounds on the signed partial sums of all degrees -/

variable {r A : ℝ} {X Y : ℕ → Poly (Rung n)}

theorem scaled_envelope (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h0 : X 0 = Y 0)
    (hs : ∀ j, X (j+1) - X j = (r:ℂ)^(j+1) • (Y (j+1) - Y j))
    (hu : ∀ j ≤ m, total (Y j) ≤ A) :
    total (X m - (r:ℂ)^(m+1) • Y m) ≤ (1-r^(m+1))*A := by
  induction m with
  | zero =>
    rw [h0,pow_one,pow_one,← one_smul ℂ (Y 0)]
    simp only [smul_smul,mul_one,← sub_smul,total_smul,show (1:ℂ)-r = ↑(1-r) by simp,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr')]
    exact mul_le_mul_of_nonneg_left (hu _ le_rfl) (sub_nonneg.mpr hr')
  | succ m ih =>
    have he : X (m+1) - (r:ℂ)^(m+1+1) • Y (m+1) =
        X m - (r:ℂ)^(m+1) • Y m +
          ((r:ℂ)^(m+1)*(1-r)) • Y (m+1) := by
      rw [sub_eq_iff_eq_add.mp (hs m),smul_sub,pow_succ _ (m+1),mul_sub,mul_one,sub_smul]
      abel
    rw [he]
    refine (total_add _ _).trans ?_
    rw [total_smul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,
      show (1:ℂ)-r = ↑(1-r) by simp,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hr')]
    refine (add_le_add (ih fun j hm => hu j (Nat.le_succ_of_le hm))
      (mul_le_mul_of_nonneg_left (hu _ le_rfl)
        (mul_nonneg (by positivity) (sub_nonneg.mpr hr')))).trans_eq ?_
    ring

def series (n : ℕ) (z t : ℝ) (R : ℕ → Rows) (m : ℕ) :=
  ∑ j ∈ range (m+1), (t:ℂ)^j • value n z (R j)

theorem interpolated (h : Domain s z t) (ht : 0 < s.limit)
    (hu : ∀ j ≤ m, total (series n z s.limit R j) ≤ A) :
    total (series n z t R m) ≤ A := by
  let r := t/s.limit
  have hr : 0 ≤ r := div_nonneg h.nonneg ht.le
  have hr' : r ≤ 1 := (div_le_one ht).mpr h.le
  have h0 : series n z t R 0 = series n z s.limit R 0 := by simp [series]
  have hs (j : ℕ) : series n z t R (j+1) - series n z t R j =
      (r:ℂ)^(j+1) • (series n z s.limit R (j+1) - series n z s.limit R j) := by
    simp only [series,Finset.sum_range_succ,add_sub_cancel_left,smul_smul,← mul_pow]
    rw [← Complex.ofReal_mul,show r * s.limit = t from div_mul_cancel₀ t ht.ne']
  have hx := total_add (series n z t R m - (r:ℂ)^(m+1) • series n z s.limit R m)
    ((r:ℂ)^(m+1) • series n z s.limit R m)
  rw [sub_add_cancel,total_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] at hx
  refine hx.trans ((add_le_add (scaled_envelope hr hr' h0 hs hu)
    (mul_le_mul_of_nonneg_left (hu _ le_rfl) (by positivity : 0 ≤ r^(m+1)))).trans_eq ?_)
  ring

end Bilayer.Triplet.Cluster.Diagram.Blend
