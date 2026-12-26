module

public import Bilayer.Reduction.Estimate
public import Bilayer.Reduction.Weights

/-! Pay for every coefficient in the single-layer dual after including the rung dynamics. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Bands Bands.Ledger Bands.Spins Bands.Factor
namespace Sheet

set_option maxHeartbeats 800000
variable {w : World} {n : ℕ}


theorem weighted (hn : 0 < w.L) (ht : w.g ≤ 0.001) (k : ℕ) (z : Cell) (a : ℤ) :
    (a:ℝ) * profile w k z - (a:ℝ)*Bilayer.Layer.input w.u k z ≤
      |(a:ℝ)| * (perturb k * w.g) := by
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (profile_loss hn ht k z) (abs_nonneg _)

theorem even_change (hn : 0 < w.L) (ht : w.g ≤ 0.001) (C : Chart) (k : ℕ) :
    evenSum C (profile w) k - evenSum C (Bilayer.Layer.input w.u) k ≤
      (evMass C k:ℝ) * (perturb (2*k) * w.g) := by
  rw [evMass_eq,evenSum,evenSum,← sum_sub_distrib,sum_mul]
  apply sum_le_sum
  intro i _
  rw [← sum_sub_distrib,sum_mul]
  exact sum_le_sum (fun _ _ => weighted hn ht _ _ _)

theorem odd_change (hn : 0 < w.L) (ht : w.g ≤ 0.001) (T : Chart) (s k : ℕ) :
    oddSum T (profile w) s k - oddSum T (Bilayer.Layer.input w.u) s k ≤
      (odMass T s k:ℝ) * (perturb k * w.g) := by
  rw [odMass_eq,oddSum,oddSum,← sum_sub_distrib,sum_mul]
  exact sum_le_sum (fun _ _ => weighted hn ht _ _ _)

theorem total_change (hn : 0 < w.L) (ht : w.g ≤ 0.001) :
    margin Singlet.terms (unroll Singlet.result.1) (profile w) -
    margin Singlet.terms (unroll Singlet.result.1) (Bilayer.Layer.input w.u)
      ≤ 24.977 * w.g := by
  have e := even_change hn ht Singlet.terms
  have o := odd_change hn ht (unroll Singlet.result.1)
  have h := add_le_add (add_le_add (add_le_add (e 0) (e 1)) (e 2))
    (add_le_add (add_le_add (o 1 1) (o 2 3)) (o 3 5))
  obtain ⟨a,b,c⟩ := ev_exact
  obtain ⟨d,f,j⟩ := od_exact
  obtain ⟨q0,q1,q2,q3,q4,q5⟩ := perturb_values
  simp only [a,b,c,d,f,j,show 2*0 = 0 from rfl,show 2*1 = 2 from rfl,
    show 2*2 = 4 from rfl,q0,q1,q2,q3,q4,q5,Nat.cast_ofNat] at h
  rw [margin,margin,← sub_div,div_le_iff₀ unit_pos]
  unfold evenPart oddPart
  rw [show (unitPrice:ℝ) = 18446744073709551616 by norm_num [unitPrice]]
  linarith only [h,w.nonneg]

end Sheet
end XY.Square.Layers
