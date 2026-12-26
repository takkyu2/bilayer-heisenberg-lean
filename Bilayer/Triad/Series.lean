module

public import Bilayer.Triad.Basis
public import Bilayer.Gram.Dot

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate
open scoped BigOperators
namespace Bilayer.Dynamic.Triad
open Translation Response Bilayer.Order
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}

variable (u : Wave (box n g))

/-- A feature and all its integer coefficients in a sum of squares. -/
abbrev Column := Feature × ℕ
abbrev Columns := List Column

def packed (w k b x y : ℕ) : ℤ :=
  SquareBand.Gram.dot w b k (SquareBand.Gram.unpack w b x k) (SquareBand.Gram.unpack w b y k)

def coeff (w i : ℕ) (a : Column) : ℝ := SquareBand.Gram.entry w a.2 i

def term (w i : ℕ) (a : Column) : Family n g :=
  (coeff w i a : ℂ) • eval u a.1

def series (w i : ℕ) : Columns → Family n g
  | [] => 0
  | a::l => term u w i a + series w i l

theorem bilinear (x y : Family n g) (a b : ℝ) :
    form ((a:ℂ) • x) ((b:ℂ) • y) = a * b * form x y := by
  rw [form,form,mul_expect]
  apply expect_congr rfl
  intro p _
  simp only [Pi.smul_apply,scale_left]
  rw [prodR_comm (x p) ((b:ℂ) • y p),scale_left,prodR_comm (y p)]
  ring

theorem distribute (x y z : Family n g) :
    form x (y+z) = form x y + form x z := by
  simp only [form,Pi.add_apply,add_right,mul_add,expect_add_distrib]

theorem distribute_left (x y z : Family n g) :
    form (x+y) z = form x z + form y z := by
  rw [swap,distribute,swap z x,swap z y]

@[simp] theorem null (x : Family n g) : form x 0 = 0 := by
  simp [form,prodR,pairing]

variable {w k b : ℕ} {x y : Column} {l : Columns}

theorem packed_eq (h : k*(2^w)^2 < 2^b) (x y : Column) :
    (packed w k b x.2 y.2 : ℝ) * form (eval u x.1) (eval u y.1) =
    ∑ i ∈ range k, form (term u w i x) (term u w i y) := by
  simp only [packed, SquareBand.Gram.dot_eq h, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
    term,bilinear,coeff]

def line (w k b : ℕ) (a d : Column) :=
  Lin.mul (packed w k b a.2 d.2) (entry a.1 d.1)

def cross (w k b : ℕ) (a : Column) (l : Columns) := l.flatMap (line w k b a)

def square (w k b : ℕ) : Columns → Lin
  | [] => []
  | a :: l => line w k b a a ++ Lin.mul 2 (cross w k b a l) ++ square w k b l

def checked (l : Columns) := l.all fun x => ready x.1

theorem checked_cons : checked (x::l) = true ↔ valid x.1 ∧ checked l = true := by
  simp only [checked,List.all_cons,Bool.and_eq_true,ready_iff]

end Bilayer.Dynamic.Triad
