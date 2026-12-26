module

public import Bilayer.Signal.Bernstein

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Signal
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Checking the sign of each Bernstein coefficient -/

namespace Blend

def lowerTerm (t : Term) : ℤ :=
  if t.1 = 0 then t.2.2 else -(|t.2.2| * rangeOf t.1)

def enough (L : Lin) : Bool :=
  let s := Lin.compact L
  (s.all fun t => decide (t.2.1 = 0)) && decide (0 ≤ (s.map lowerTerm).sum)

variable {u : Wave (box n g)} {l r : ℤ} {x y : ℝ} {A B : Lin}

theorem term_min (hu : mass u = 1) (t : Term) (ht : t.2.1 = 0) :
    (lowerTerm t:ℝ) ≤ obs u t.1*g^t.2.1*t.2.2 := by
  rw [lowerTerm,ht,pow_zero,mul_one]
  split
  next h => rw [h,obs_unit,one_mul]
  next =>
    push_cast
    have hh : |obs u t.1 * t.2.2| ≤ |(t.2.2:ℝ)| * rangeOf t.1 := by
      rw [abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (obs_abs hu _) (abs_nonneg _)
    exact (abs_le.mp hh).1

theorem min_val (hu : mass u = 1) {L : Lin} (h : L.all fun t => decide (t.2.1 = 0)) :
    ((L.map lowerTerm).sum : ℝ) ≤ Lin.val u L := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.map_cons,List.sum_cons,Int.cast_add,Lin.val_cons]
    exact add_le_add (term_min hu t h.1) (ih h.2)

theorem enough_ok (hu : mass u = 1) (h : enough A) : 0 ≤ Lin.val u A := by
  simp only [enough,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [← Lin.val_compact]
  exact le_trans (by exact_mod_cast h.2) (min_val hu h.1)

def test (l r : ℤ) (A B : Lin) : Prop :=
  short A ∧ short B ∧ enough (part l r 0 A) ∧
    enough (part l r 1 A ++ part l r 0 B) ∧
    enough (part l r 2 A ++ part l r 1 B) ∧
    enough (part l r 3 A ++ part l r 2 B) ∧ enough (part l r 3 B)

theorem test_ok (hu : mass u = 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : y+x = 1) (he : 1000*g = l*y+r*x) (ht : test l r A B) :
    0 ≤ y * Lin.val u A + x * Lin.val u B := by
  obtain ⟨ha,hb,h₀,h₁,h₂,h₃,h₄⟩ := ht
  have he₁ := enough_ok hu h₁
  have he₂ := enough_ok hu h₂
  have he₃ := enough_ok hu h₃
  rw [Lin.val_append] at he₁ he₂ he₃
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 1000000000 by norm_num)
  linear_combination y^4 * enough_ok hu h₀ + (y^3*x)*he₁ + (y^2*x^2)*he₂ +
    (y*x^3)*he₃ + x^4 * enough_ok hu h₄ - y * expand (u:=u) h he ha - x * expand (u:=u) h he hb

end Blend
end Bilayer.Signal
