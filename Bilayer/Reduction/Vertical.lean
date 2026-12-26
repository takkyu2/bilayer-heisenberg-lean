module

public import Bilayer.Reduction.World
public import Bilayer.Layer.Eligible

/-! Norm and support of a commutator with only the vertical interactions. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Bilayer.Pole (operator amount Bond)
open Bilayer.Layer (step_dir many)
open Strand
open scoped Matrix.Norms.L2Operator
namespace Sheet

set_option maxHeartbeats 800000
variable {w : World} {n : ℕ}
variable {k : ℕ} {a g : ℝ} {A : Op (Vertex n)}

def vertical (n : ℕ) (g : ℝ) :=
  ∑ r : Bilayer.Rung n, (amount g (r,0) : ℂ) • Bilayer.Pole.term (r,0)

theorem operator_step (g : ℝ) (A : Op (Vertex n)) :
    adOp (operator n g) A = ∑ d, ∑ r : Bilayer.Rung n,
      (amount g (r,d) : ℂ) • adOp (Bilayer.Pole.term (r,d)) A := by
  rw [operator,sum_ad,Fintype.sum_prod_type,sum_comm]
  simp only [adOp,Matrix.smul_mul,Matrix.mul_smul,smul_sub]

theorem add_vertical (n : ℕ) (g : ℝ) :
    operator n g = operator n 0 + vertical n g := by
  have hw (r : Bilayer.Rung n) : (amount 0 (r,0) : ℂ) = 0 := by
    simp [amount,Bilayer.box]
  have hh (r : Bilayer.Rung n) (d : Fin 5) (hd : d ≠ 0) :
      amount g (r,d) = amount 0 (r,d) := by simp [amount,Bilayer.box,hd]
  rw [operator,operator,vertical,Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type,← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  simp only [Fin.sum_univ_five,hw,zero_smul,
    hh r 1 (by decide),hh r 2 (by decide),hh r 3 (by decide),hh r 4 (by decide)]
  abel

theorem step_rung (hg : 0 ≤ g) (h : Pack (Vertex n) k a A) :
    Pack (Vertex n) (k+1) (g*(k*a)) (adOp (vertical n g) A) := by
  induction h with
  | atom s hs h ha =>
    have t := step_dir (g:=g) hs h ha 0
    have hh : (Bilayer.box n g).w 0 = g := max_eq_left hg
    rw [hh] at t
    rw [vertical,sum_ad]
    simpa only [adOp,Matrix.smul_mul,Matrix.mul_smul,smul_sub] using! t
  | add _ _ h j => rw [ad_linear,mul_add,mul_add]; exact h.add j
  | scale z _ h => rw [ad_smul,mul_left_comm (k:ℝ) ‖z‖,mul_left_comm g ‖z‖]; exact .scale z h
  | bound _ _ h => exact h.bound (by gcongr)

theorem step_all (hg : g ≤ 0.001) (h : Pack (Vertex n) k a A) :
    Pack (Vertex n) (k+1) (4.001*k*a) (adOp (operator n g) A) := by
  induction h with
  | atom s hs h ha =>
    have hm : (∑ d, (Bilayer.box n g).w d) ≤ 4.001 := by
      have hv : max g 0 ≤ 0.001 := max_le hg (by norm_num)
      by_cases hn : n = 0 <;> norm_num [Bilayer.box,Bilayer.cost,Fin.sum_univ_five,hn] <;> linarith
    rw [operator_step]
    refine (many _ _ _ (step_dir hs h ha)).bound ?_
    rw [← sum_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right hm (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans ha))
  | add _ _ h j => rw [ad_linear,mul_add]; exact h.add j
  | scale z _ h => rw [ad_smul,mul_left_comm _ ‖z‖]; exact .scale z h
  | bound _ _ h => exact h.bound (by gcongr)

end Sheet
end XY.Square.Layers
