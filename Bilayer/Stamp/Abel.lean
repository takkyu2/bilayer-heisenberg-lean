module

public import Bilayer.Stamp.Cover

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Weighted.Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows}

/-! # Interpolation of signed partial sums without taking absolute values
at each degree -/

variable {r A : ℝ} {F G : ℕ → Poly R}

theorem envelope (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h0 : F 0 = 0) (hg : G 0 = 0)
    (hs : ∀ j, F (j+1) - F j = (r:ℂ)^(j+1) • (G (j+1) - G j))
    (hu : ∀ j, 0 < j → j ≤ m → total (G j) ≤ A) :
    total (F m - (r:ℂ)^(m+1) • G m) ≤ (r - r^(m+1))*A := by
  induction m with
  | zero => simp [h0,hg]
  | succ m ih =>
    have he : F (m+1) - (r:ℂ)^(m+1+1) • G (m+1) =
        F m - (r:ℂ)^(m+1) • G m +
          ((r:ℂ)^(m+1)*(1-r)) • G (m+1) := by
      rw [sub_eq_iff_eq_add.mp (hs m),smul_sub,pow_succ _ (m+1),mul_sub,mul_one,sub_smul]
      abel
    rw [he]
    refine (total_add _ _).trans ?_
    rw [total_smul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,
      show (1:ℂ)-r = ↑(1-r) by simp,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hr')]
    refine (add_le_add (ih fun j hj hm => hu j hj (Nat.le_succ_of_le hm))
      (mul_le_mul_of_nonneg_left (hu _ (by omega) le_rfl)
        (mul_nonneg (by positivity) (sub_nonneg.mpr hr')))).trans_eq ?_
    ring

theorem abel_bound (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h0 : F 0 = 0) (hg : G 0 = 0)
    (hs : ∀ j, F (j+1) - F j = (r:ℂ)^(j+1) • (G (j+1) - G j))
    (hm : 0 < m) (hu : ∀ j, 0 < j → j ≤ m → total (G j) ≤ A) :
    total (F m) ≤ r*A := by
  have hx := total_add (F m - (r:ℂ)^(m+1) • G m) ((r:ℂ)^(m+1) • G m)
  rw [sub_add_cancel,total_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] at hx
  refine hx.trans ((add_le_add (envelope hr hr' h0 hg hs hu)
    (mul_le_mul_of_nonneg_left (hu _ hm le_rfl) (by positivity : 0 ≤ r^(m+1)))).trans_eq ?_)
  ring
end Bilayer.Triplet.Cluster.Stamp
