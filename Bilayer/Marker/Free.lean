module

public import Bilayer.Marker.Symbol
public import Bilayer.Cluster.Column

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function


variable {R : Type} [Fintype R] [DecidableEq R]
variable {x y : Poly R} {i j : R} {M : Finset R}

open Diagram
variable {z u : ℝ} {X Y Z F T : Poly R}

theorem twice_return (hz : 0 < z) (h : i ≠ j) (hi : Filled i T) (hj : Filled j T) :
    (2:ℂ) • away i (pairOp z i j T) = -Diagram.trace z i j T := by
  rw [pair_return hz h hi hj,smul_smul,Diagram.trace,LinearMap.smul_apply,← neg_smul]
  congr 1
  ring

theorem twice_move (hz : 0 < z) (h : i ≠ j) (hi : Filled i T) (hj : Clear j T) :
    (2:ℂ) • pairOp z i j T = -shift i j T := by
  rw [pair_move hz h hi hj,LinearMap.smul_apply,smul_smul,show (2:ℂ)*(-1/2) = -1 by norm_num,
    neg_one_smul]
  rfl

theorem reduce_inverse (i j : R) (z : ℝ) (x : Poly R)
    (hi : Filled i T) (hj : Filled j T) :
    localInverse i j x * (shift i j T - cord z i j * Diagram.trace z i j T - Diagram.trace z i j T) =
      shift i j T - (cord z i j - single i j x - single j i x - joint i j x +
        single i j x * single j i x) * Diagram.trace z i j T - Diagram.trace z i j T := by
  have hs : localInverse i j x * shift i j T = shift i j T :=
    inverse_both (filled_shift' i j hj) (filled_shift i j hi) _
  have hc : localInverse i j x * (cord z i j * Diagram.trace z i j T) =
      cord z i j * Diagram.trace z i j T := inverse_both ((cord_left i j z).mul _) ((cord_right i j z).mul _) _
  rw [mul_sub,mul_sub,hs,hc,inverse_pair,reverseDouble]
  ring

set_option maxHeartbeats 650000 in
theorem free_eq (hz : 0 < z) (h : i ≠ j) (hx : x 0 = 1) (u : ℝ)
    (hi : Filled i T) (hj : Clear j T) :
    bill z u i j x T = pairOp z i j T +
      away j (pairOp z j i (single j i x * T)) +
      (1/2:ℂ) • growth z u i j (single i j x) (single j i x) (joint i j x)
        (Diagram.trace z i j (double i j x)) T := by
  have hy := single_filled j i x
  have h₁ := twice_return hz h.symm (hy.mul T) (hi.mul_right (single j i x))
  rw [Diagram.trace,LinearMap.smul_apply,trace_swap j i] at h₁
  change _ = -Diagram.trace z i j _ at h₁
  have h₂ := twice_return hz h (double_filled i j x).1 (double_filled i j x).2
  apply smul_right_injective _ (show (2:ℂ) ≠ 0 by norm_num)
  dsimp only
  rw [free_formula hz h hx u hi hj,balance,returnPart,smul_sub,smul_add,smul_sub,smul_add,
    ← mul_smul_comm,← smul_mul_assoc,← mul_smul_comm,smul_sub,← smul_mul_assoc _ (_ + _),
    ← mul_smul_comm _ (single j i x),← smul_mul_assoc _ (away i _),smul_add,h₂,smul_smul,
    twice_move hz h hi hj,twice_move hz h (single_filled i j x) (single_clear _ _ _),
    double_exchange hz h (hi.mul_right _) (hy.mul _),reduce_inverse i j _ _ (hi.mul_right _) (hy.mul _)]
  rw [smul_add,smul_add,h₁,twice_move hz h hi hj,smul_smul,show (2:ℂ)*(1/2) = 1 by norm_num,
    one_smul,growth_eq]
  ring

end Bilayer.Triplet.Cluster.Marker
