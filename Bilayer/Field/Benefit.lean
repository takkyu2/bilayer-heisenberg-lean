module

public import Bilayer.Field.Exclude
public import Bilayer.Field.Raw

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Field
open SquareBand.Film

open SquareBand SquareBand.Strip SquareBand.Bath SquareBand.Reflection SquareBand.Film
open SquareBand.Strip.Lanes SquareBand.Strip.Test
open SquareBand.Input.Plane
open Matrix Finset
open scoped Kronecker

variable {U : Type} [Fintype U] {q : U} {T : Bool → U → Col 2 → Bath.Mat (Fin 32)}
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1048576


/-- Twice the row average magnetisation (two rows). -/
theorem benefit (ht : Ready T (fun b => diagonal (probIn b)) q table) :
    2 * (6785/10000) ≤ gain T (fun b => diagonal (probIn b)) := by
  have hm (b : Bool) (i : Fin 2) :
      6785/10000 ≤ score T (fun s => diagonal (probIn s)) b (dot (0 : Fin 1) i 0) :=
    le_trans (by norm_num [debit,amp,kept]) (ht.physical b (dot_bound _ _ _).lower (sampled b i))
  have hh (b : Bool) : 2*(6785/10000) ≤
      score T (fun s => diagonal (probIn s)) b (pointSum 2) := by
    rw [pointSum,Fin.sum_univ_two,score,Matrix.mul_add,trace_add]
    rw [two_mul]
    exact add_le_add (hm b 0) (hm b 1)
  unfold gain average
  unfold score at hh
  linarith only [hh false,hh true]

theorem cost_limit (ht : Ready T (fun b => diagonal (probIn b)) q table) :
    Film.cost T (fun b => diagonal (probIn b)) (centerBit 3) (coef (1/2) 1)
        (familyK plates) (familyA plates) ≤ -8 * (668778532/10^9) := by
  have hh := scores_ok.total ht
  have h₁ : 16*(2:ℝ)*(177774342/10^9) ≤
      minimums.total (3+1+3) 1 + minimums.total (3+1+3) 2 := by
    norm_num [Gains.total,Gains.amount,minimums,Span,Fin.sum_univ_succ,Fintype.sum_bool,
      debit,amp,kept,tol]
  have h₂ : 16*(2:ℝ)*(156614924/10^9) ≤ minimums.total (3+1+3) 0 := by
    norm_num [Gains.total,Gains.amount,minimums,Span,Fin.sum_univ_succ,Fintype.sum_bool,
      debit,amp,kept,tol]
  have he := cost_formula (T := T) (ρ := fun s => diagonal (probIn s)) (centerBit 3)
    plates (coef (1/2) 1)
  simp [Axis,Fin.sum_univ_succ,coef] at he
  linarith only [he,h₁.trans (add_le_add (hh 1) (hh 2)),h₂.trans (hh 0)]

end Bilayer.Field
