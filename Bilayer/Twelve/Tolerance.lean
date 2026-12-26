module

public import Bilayer.Twelve.Gram

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block.Twelve
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Transfer a Gram lower bound across a uniform entrywise error -/

variable {r : ℕ}

def eye (r : ℕ) : Table r := fun i j => if i = j then 1 else 0
def sheet (r : ℕ) : Table r := fun _ _ => 1

theorem eval_eye (v : Fin r → ℝ) :
    evalQ (eye r) v = ∑ i, (v i)^2 := by
  simp [evalQ,eye,ite_mul,sq]

theorem eval_sub (M N : Table r) (v : Fin r → ℝ) :
    evalQ (M - N) v = evalQ M v - evalQ N v := by
  simp only [evalQ,Pi.sub_apply,Int.cast_sub,sub_mul,sum_sub_distrib]

theorem error_term {m e : ℤ} (hm : |m| ≤ e) (a b : ℝ) :
    -(e:ℝ) * (a^2 + b^2) / 2 ≤ m * a * b := by
  have hh : |(m:ℝ)| ≤ (e:ℝ) := by exact_mod_cast hm
  have hn : 0 ≤ (e:ℝ) := le_trans (abs_nonneg _) hh
  have t : |a*b| ≤ (a^2+b^2)/2 := by
    rw [abs_le]
    constructor <;> nlinarith only [sq_nonneg (a-b),sq_nonneg (a+b)]
  have h : |(m:ℝ) * (a*b)| ≤ e * ((a^2+b^2)/2) := by
    rw [abs_mul]
    exact mul_le_mul hh t (abs_nonneg _) hn
  linarith only [(abs_le.mp h).1]

theorem eval_error {M : Table r} {e : ℤ} (h : Small M e) (v : Fin r → ℝ) :
    -((r:ℝ)*e) * ∑ i, (v i)^2 ≤ evalQ M v := by
  calc
    _ = ∑ i, ∑ j, -(e:ℝ) * ((v i)^2 + (v j)^2) / 2 := by
      simp only [← sum_div,← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul]
      ring
    _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun j _ => error_term (h i j) _ _

def remainder (s e : ℤ) (M N : Table r) : Table r :=
  s • M - N - (r*e : ℤ) • eye r

theorem error_transfer {M N : Table r} {s e : ℤ} (hs : 0 < s)
    (hp : ∀ v, 0 ≤ evalQ N v) (h : Small (remainder s e M N) e) (v : Fin r → ℝ) :
    0 ≤ evalQ M v := by
  have t := eval_error h v
  rw [remainder,eval_sub,eval_sub,evalQ_smul,evalQ_smul,eval_eye,Int.cast_mul,
    Int.cast_natCast] at t
  have hh : (0:ℝ) < s := by exact_mod_cast hs
  exact nonneg_of_mul_nonneg_right (by linarith only [t,hp v] : 0 ≤ (s:ℝ) * evalQ M v) hh

theorem Small.sub {M N : Table r} {a b : ℤ} (h : Small M a) (k : Small N b) :
    Small (M - N) (a+b) := by
  intro i j
  exact (abs_sub _ _).trans (add_le_add (h i j) (k i j))

theorem Small.smul {M : Table r} {a : ℤ} (h : Small M a) (s : ℤ) :
    Small (s • M) (|s| * a) := by
  intro i j
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _)

theorem eye_small (r : ℕ) : Small (eye r) 1 := by
  intro i j; unfold eye; split <;> simp

theorem sheet_small (r : ℕ) : Small (sheet r) 1 := by
  intro i j; simp [sheet]

end Bilayer.Block.Twelve
