module

public import Bilayer.Paths.Open

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Spin Corner


variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j f k : R} {x y : Poly R} {M : Finset R}
variable {z u A B : ℝ}

/-! # Occupied bonds with both classes of moves removed -/

variable {v a b H r s : ℝ} {d e : Poly R}

theorem both_paths (hz : 0 < z) (hu : 0 ≤ u) (h : i ≠ j) (hx : x 0 = 1)
    (hi : total (single i j x) ≤ a) (hj : total (single j i x) ≤ b)
    (hp : total (joint i j x + deposit z u i j) ≤ B) (hB : total (balance z u i j x) ≤ H)
    (hi' : total (single i j x + d) ≤ a - r*stake z u - 5*stake z v)
    (hj' : total (single j i x + e) ≤ b - s*stake z u - 5*stake z v)
    (hyi : Filled i y) (hyj : Filled j y) :
    total (bill z (raised u) i j x y - (Spin.adjusted u i j y + Spin.adjusted u j i y) -
      (innerPart z i j e y + innerPart z j i d y)) +
      ((r+s) * (Real.sqrt 3*u/8) + 10*(Real.sqrt 3*v/8)) * total (tracePair i j y) ≤
      loadPair a b B * (1/(2*z^2)*total (tracePair i j y)) + (H+credit u)*total y := by
  have hc : 0 ≤ credit u := by unfold credit; positivity
  have ht := (total_mul _ y).trans (mul_le_mul_of_nonneg_right hB (total_nonneg _))
  have hL := (total_mul _ (away i (pairOp z i j y))).trans
    (mul_le_mul_of_nonneg_right (inverse_part hi hj hp hi' hj') (total_nonneg _))
  rw [total_return hz h hyi hyj] at hL
  have hjm : away j (pairOp z j i y) = away i (pairOp z i j y) := by
    rw [pair_return hz h.symm hyj hyi,pair_return hz h hyi hyj,trace_swap]
  have eq : bill z (raised u) i j x y - (Spin.adjusted u i j y + Spin.adjusted u j i y) =
      (localInverse i j x - deposit z u i j) * away i (pairOp z i j y) -
        balance z u i j x * y - (credit u:ℂ) • y := by
    rw [raised_bill,internal_formula hz h hx u hyi hyj,hyi,hyj,Spin.adjusted,Spin.adjusted,
      sub_add_sub_comm,← twice_active hz h hyi hyj,recoil,sub_mul,smul_add]
    abel
  have E : ∀ L : Poly R, L * away i (pairOp z i j y) - balance z u i j x * y - (credit u:ℂ) • y -
      (innerPart z i j e y + innerPart z j i d y) =
      (L - d - e) * away i (pairOp z i j y) - balance z u i j x * y - (credit u:ℂ) • y := by
    intro L
    rw [innerPart,innerPart,hjm,sub_mul,sub_mul]
    abel
  rw [eq,E]
  refine (add_le_add_left ((total_sub _ _).trans
    (add_le_add ((total_sub _ _).trans (add_le_add hL ht)) le_rfl)) _).trans ?_
  rw [total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  unfold loadPair
  have h₁ := congrArg (fun t : ℝ => t * total (tracePair i j y)) (inner_refund hz u (r+s))
  have h₂ := congrArg (fun t : ℝ => t * total (tracePair i j y)) (inner_refund hz v 10)
  linarith only [h₁,h₂]

end Bilayer.Triplet.Cluster.Paths
