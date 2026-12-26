module

public import Bilayer.Spin.Touch

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Spin
open Function Translation

variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j : R} {D M : Finset R} {k l : Key R} {x y : Poly R}

/-! # Removing the internal exchanges from the absolute sum -/

variable {z u a b H B : ℝ}

theorem raised_bill (z u : ℝ) (i j : R) (x y : Poly R) :
    bill z (raised u) i j x y = bill z u i j x y - (shift:ℂ) • (hit i y + hit j y) := by
  rw [bill_eq,bill_eq,raised_eq,Complex.ofReal_add,add_smul,sub_add_eq_sub_sub]

theorem outer_cost (u z : ℝ) {T : ℝ} (hy : Filled i y) (hj : Clear j y)
    (h : total (bill z u i j x y) ≤ T * total y) :
    total (bill z (raised u) i j x y) ≤ (T+shift)*total y := by
  rw [raised_bill,hy,hj,add_zero,add_mul]
  refine (total_sub _ _).trans (add_le_add h ?_)
  rw [total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold shift; norm_num)]

theorem without_active (hz : 0 < z) (hu : 0 ≤ u) (h : i ≠ j) (hx : x 0 = 1)
    (hi : total (single i j x) ≤ a) (hj : total (single j i x) ≤ b)
    (hp : total (joint i j x + deposit z u i j) ≤ B) (hB : total (balance z u i j x) ≤ H)
    (hyi : Filled i y) (hyj : Filled j y) :
    total (bill z (raised u) i j x y - (adjusted u i j y + adjusted u j i y)) ≤
      loadPair a b B * (1/(2*z^2)*total (tracePair i j y)) + (H+credit u)*total y := by
  have hc : 0 ≤ credit u := by unfold credit; positivity
  have ht := (total_mul _ y).trans (mul_le_mul_of_nonneg_right hB (total_nonneg _))
  have hL := (total_mul _ (away i (pairOp z i j y))).trans
    (mul_le_mul_of_nonneg_right (reduced_inverse hi hj hp) (total_nonneg _))
  rw [total_return hz h hyi hyj] at hL
  have eq : bill z (raised u) i j x y - (adjusted u i j y + adjusted u j i y) =
      (localInverse i j x - deposit z u i j) * away i (pairOp z i j y) -
        balance z u i j x * y - (credit u:ℂ) • y := by
    rw [raised_bill,internal_formula hz h hx u hyi hyj,hyi,hyj,adjusted,adjusted,
      sub_add_sub_comm,← twice_active hz h hyi hyj,recoil,sub_mul,smul_add]
    abel
  rw [eq]
  refine (total_sub _ _).trans ?_
  rw [total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  exact (add_le_add ((total_sub _ _).trans (add_le_add hL ht)) le_rfl).trans_eq (by ring)

end Bilayer.Triplet.Cluster.Spin
