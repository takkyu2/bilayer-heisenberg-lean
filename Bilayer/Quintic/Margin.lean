module

public import Bilayer.Quintic.Quartic

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Quintic
open Cert

open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open Signal
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Six control coefficients of the blended inequality -/

open Signal.Blend (enough enough_ok)

variable {u : Wave (box n g)} {l r : ℤ} {x y : ℝ} {A B : Lin}

def test (l r : ℤ) (A B : Lin) : Prop :=
  short A ∧ short B ∧ enough (part l r 0 A) ∧
    enough (part l r 1 A ++ part l r 0 B) ∧
    enough (part l r 2 A ++ part l r 1 B) ∧
    enough (part l r 3 A ++ part l r 2 B) ∧
    enough (part l r 4 A ++ part l r 3 B) ∧ enough (part l r 4 B)

theorem test_ok (hu : mass u = 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : y+x = 1) (he : 1000*g = l*y+r*x) (ht : test l r A B) :
    0 ≤ y * Lin.val u A + x * Lin.val u B := by
  obtain ⟨ha,hb,h₀,h₁,h₂,h₃,h₄,h₅⟩ := ht
  have he₁ := enough_ok hu h₁
  have he₂ := enough_ok hu h₂
  have he₃ := enough_ok hu h₃
  have he₄ := enough_ok hu h₄
  rw [Lin.val_append] at he₁ he₂ he₃ he₄
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 1000000000000 by norm_num)
  linear_combination y^5 * enough_ok hu h₀ + (y^4*x)*he₁ + (y^3*x^2)*he₂ +
    (y^2*x^3)*he₃ + (y*x^4)*he₄ + x^5 * enough_ok hu h₅ - y * expand (u:=u) h he ha - x * expand (u:=u) h he hb

end Bilayer.Quintic
