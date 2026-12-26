module

public import Bilayer.Cert.Tags
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

namespace Bilayer.Cert
open Finset


/-! # Homogenization on a rational interval -/

inductive Expr
  | lit (a : ℤ)
  | var
  | add (a b : Expr)
  | mul (a b : Expr)
  | neg (a : Expr)
  | sq (a : Expr)

instance : Add Expr := ⟨Expr.add⟩
instance : Mul Expr := ⟨Expr.mul⟩
instance : Neg Expr := ⟨Expr.neg⟩
instance : Sub Expr := ⟨fun f g => f + (-g)⟩

namespace Expr

def eval (x : ℝ) : Expr → ℝ
  | lit a => a
  | var => x
  | add a b => eval x a + eval x b
  | mul a b => eval x a * eval x b
  | neg a => -eval x a
  | sq a => (eval x a)^2

def degree : Expr → ℕ
  | lit _ => 0
  | var => 1
  | add a b => max a.degree b.degree
  | mul a b => a.degree + b.degree
  | neg a => a.degree
  | sq a => a.degree * 2

def code (u v : Tag) : Expr → Tag
  | lit a => num a
  | var => u
  | add a b => code u v a * v^(b.degree - a.degree) + code u v b * v^(a.degree - b.degree)
  | mul a b => code u v a * code u v b
  | neg a => -code u v a
  | sq a => (code u v a)^(2:ℕ)

theorem code_at {w : ℕ} {x u v : ℝ} {a b : Tag} (ha : At w x a u) (hb : At w x b v)
    (hv : 0 < v) (e : Expr) :
    At w x (code a b e) (eval (u/v) e * v^e.degree) := by
  induction e with
  | lit i => simp only [code,eval,degree,pow_zero,mul_one]; exact integer ..
  | var => simp only [code,eval,degree,pow_one,div_mul_cancel₀ _ hv.ne']; exact ha
  | add i j ih jh =>
    have h := (ih.mul (hb.pow (j.degree - i.degree))).add
      (jh.mul (hb.pow (i.degree - j.degree)))
    rw [mul_assoc,← pow_add,mul_assoc (eval _ j),← pow_add,
      show i.degree + (j.degree - i.degree) = max i.degree j.degree by omega,
      show j.degree + (i.degree - j.degree) = max i.degree j.degree by omega,
      ← add_mul] at h
    exact h
  | mul i j ih jh =>
    rw [code,eval,degree,pow_add,mul_mul_mul_comm]
    exact ih.mul jh
  | neg i ih => rw [code,eval,degree,neg_mul]; exact ih.neg
  | sq i ih => rw [code,eval,degree,pow_mul,← mul_pow]; exact ih.pow _

@[simp] theorem eval_add (x : ℝ) (p q : Expr) : eval x (p+q) = eval x p + eval x q := rfl
@[simp] theorem eval_mul (x : ℝ) (p q : Expr) : eval x (p*q) = eval x p * eval x q := rfl
@[simp] theorem eval_sub (x : ℝ) (p q : Expr) : eval x (p-q) = eval x p - eval x q := rfl
@[simp] theorem eval_neg (x : ℝ) (p : Expr) : eval x (-p) = -eval x p := rfl

end Expr

/-- An inequality, a conjunction, or a choice. The choice may vary by subinterval. -/
inductive Formula
  | nn (e : Expr)
  | both (f g : Formula)
  | either (f g : Formula)

namespace Formula
def valid (x : ℝ) : Formula → Prop
  | nn e => 0 ≤ e.eval x
  | both f g => valid x f ∧ valid x g
  | either f g => valid x f ∨ valid x g

def test (w : ℕ) (a b : Tag) : Formula → Bool
  | nn e => accepts w (e.code a b)
  | both f g => test w a b f && test w a b g
  | either f g => test w a b f || test w a b g

theorem test_at {w : ℕ} {x u v : ℝ} {a b : Tag} (ha : At w x a u) (hb : At w x b v)
    (hv : 0 < v) (hx : 0 ≤ x) {f : Formula} (h : test w a b f) :
    valid (u/v) f := by
  induction f with
  | nn e =>
    have he := (e.code_at ha hb hv).nonneg hx h
    exact nonneg_of_mul_nonneg_left he (pow_pos hv _)
  | both _ _ ih jh =>
    rw [test,Bool.and_eq_true] at h
    exact And.intro (ih h.1) (jh h.2)
  | either _ _ ih jh =>
    rw [test,Bool.or_eq_true] at h
    exact h.imp ih jh

/-- Test the half-open cell [a/d,b/d). -/
def cell (w : ℕ) (a b d : ℤ) (f : Formula) :=
  test w (num a + num b * arg w) (num d + num d * arg w) f

theorem cell_valid {w : ℕ} {a b d : ℤ} {f : Formula} {z : ℝ} (hd : 0 < (d:ℝ))
    (ha : (a:ℝ) ≤ z*d) (hb : z*d < b) (h : cell w a b d f) : valid z f := by
  let x := (z*d-a)/(b-z*d)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb.le)
  have hv : 0 < (d:ℝ) + d*x := by positivity
  have h₁ := (integer x w a).add ((integer x w b).mul (variableAt x w))
  have h₂ := (integer x w d).add ((integer x w d).mul (variableAt x w))
  have he : ((a:ℝ) + b*x) / (d + d*x) = z := by
    rw [div_eq_iff hv.ne']
    unfold x
    field_simp [(sub_pos.mpr hb).ne']
    ring
  rw [← he]
  exact test_at h₁ h₂ hv hx h

/-- Each listed rational endpoint starts the next cell. The tail is checked up to b. -/
def cover (w : ℕ) (b d : ℤ) (f : Formula) : ℤ → List ℤ → Bool
  | a, [] => cell w a b d f
  | a, i::s => cell w a i d f && cover w b d f i s

theorem cover_valid {w : ℕ} {a b d : ℤ} {f : Formula} {z : ℝ} {s : List ℤ}
    (hd : 0 < (d:ℝ)) (ha : (a:ℝ) ≤ z*d) (hb : z*d < b)
    (h : cover w b d f a s) : valid z f := by
  induction s generalizing a with
  | nil => exact cell_valid hd ha hb h
  | cons i s ih =>
    rw [cover,Bool.and_eq_true] at h
    rcases lt_or_ge (z*d) (i:ℝ) with hi|hi
    · exact cell_valid hd ha hi h.1
    exact ih hi h.2

end Formula
end Bilayer.Cert
