module

public import Bilayer.Quintic.Interval

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Quintic
open Cert
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open Signal
open Signal.Blend (enough enough_ok line move line_le)

variable {n : ℕ} {g x y : ℝ} {u : Wave (box n g)}

/-- The six homogeneous coefficients need only be nonnegative on each of
two cones in the first quadrant, with a freely chosen rational split. -/
structure Quint where
  a : Lin
  b : Lin
  c : Lin
  d : Lin
  e : Lin
  f : Lin

namespace Quint

def eval (C : Quint) (u : Wave (box n g)) (x y : ℝ) : ℝ :=
  y^5*Lin.val u C.a + y^4*x*Lin.val u C.b + y^3*x^2*Lin.val u C.c +
    y^2*x^3*Lin.val u C.d + y*x^4*Lin.val u C.e + x^5*Lin.val u C.f

def ok (C : Quint) : Prop :=
  enough C.a ∧ enough C.b ∧ enough C.c ∧ enough C.d ∧ enough C.e ∧ enough C.f

def rev (C : Quint) : Quint := ⟨C.f,C.e,C.d,C.c,C.b,C.a⟩

def wedge (C : Quint) (p q : ℤ) : Quint :=
  ⟨C.a,
    Lin.mul (5*q) C.a ++ Lin.mul p C.b,
    Lin.mul (10*q^2) C.a ++ Lin.mul (4*p*q) C.b ++ Lin.mul (p^2) C.c,
    Lin.mul (10*q^3) C.a ++ Lin.mul (6*p*q^2) C.b ++ Lin.mul (3*p^2*q) C.c ++ Lin.mul (p^3) C.d,
    Lin.mul (5*q^4) C.a ++ Lin.mul (4*p*q^3) C.b ++ Lin.mul (3*p^2*q^2) C.c ++
      Lin.mul (2*p^3*q) C.d ++ Lin.mul (p^4) C.e,
    Lin.mul (q^5) C.a ++ Lin.mul (p*q^4) C.b ++ Lin.mul (p^2*q^3) C.c ++
      Lin.mul (p^3*q^2) C.d ++ Lin.mul (p^4*q) C.e ++ Lin.mul (p^5) C.f⟩

def test (C : Quint) (p q : ℤ) := 0 < p ∧ 0 < q ∧ (C.wedge p q).ok ∧ (C.rev.wedge q p).ok

theorem turn (C : Quint) (u : Wave (box n g)) (x y : ℝ) :
    C.rev.eval u x y = C.eval u y x := by
  simp only [eval,rev]
  ring

set_option maxHeartbeats 1100000 in
theorem evaluate (C : Quint) (u : Wave (box n g)) (x y : ℝ) (p q : ℤ) :
    (C.wedge p q).eval u x y = C.eval u (p*x) (y+q*x) := by
  simp only [eval,wedge,Lin.val_append,Lin.val_mul]
  push_cast
  ring

variable {C : Quint} {p q : ℤ}

theorem accepted (hu : mass u = 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : C.ok) : 0 ≤ C.eval u x y := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
  have h₁ := enough_ok hu ha
  have h₂ := enough_ok hu hb
  have h₃ := enough_ok hu hc
  have h₄ := enough_ok hu hd
  have h₅ := enough_ok hu he
  have h₆ := enough_ok hu hf
  unfold eval
  positivity

theorem low (hu : mass u = 1) (hx : 0 ≤ x) (hp : 0 < p)
    (ht : q*x ≤ p*y) (h : (C.wedge p q).ok) : 0 ≤ C.eval u x y := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have he : 0 ≤ y-q*(x/p) := by
    rw [sub_nonneg,← mul_div_assoc,div_le_iff₀ hp',mul_comm y]
    exact ht
  have H := accepted hu (div_nonneg hx hp'.le) he h
  rwa [evaluate,mul_div_cancel₀ _ hp'.ne',sub_add_cancel] at H

theorem holds (hu : mass u = 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : C.test p q) : 0 ≤ C.eval u x y := by
  obtain ⟨hp,hq,ha,hb⟩ := ht
  rcases le_total (q*x) (p*y) with h|h
  · exact low hu hx hp h ha
  rw [← turn]
  exact low hu hy hq h hb

end Quint

end Bilayer.Quintic
