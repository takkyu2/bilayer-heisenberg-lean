module

public import Bilayer.Flips.Mean

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic.Flips
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}
variable {i j k l : Site P} {u : Wave P} {z : ℂ}


/-- Marshall inequalities in the same integer observable basis as the moment matrices. -/
inductive Rule
  | diagonal (x y : Addr)
  | paired (x y a b : Addr) (plus : Bool)
  | quadruple (x y a b : Addr)

def rule : Rule → Lin
  | .diagonal x y => Lin.mul (sideSign x y) (Lin.s x y)
  | .paired x y a b plus =>
    if Lin.near y && Lin.near a && Lin.near b && decide (y ≠ a ∧ y ≠ b ∧ a ≠ b) then
      Lin.mul (10 * sideSign x y) (Lin.s x y) ++
        Lin.mul (if plus then 1 else -1) (Lin.diff (Lin.mul 4 (Lin.f x y a b))
          (Lin.f x a y b ++ Lin.f x b y a))
    else []
  | .quadruple x y a b =>
    if Lin.near x && Lin.near y && Lin.near a && Lin.near b &&
        decide (x ≠ y ∧ y ≠ a ∧ y ≠ b ∧ a ≠ b) then
      Lin.mul (sideSign x y * sideSign a b)
        (Lin.diff (Lin.mul 3 (Lin.f x y a b ++ Lin.f x a y b))
          (Lin.mul 2 (Lin.f x b y a)))
    else []

variable {v : Wave (box n g)}

theorem rule_nonneg (hn : 12 < side n) (hg : 0 ≤ g) (hv : Ground (box n g) v)
    (r : Rule) : 0 ≤ Lin.val v (rule r) := by
  cases r with
  | diagonal x y =>
    simp only [rule, Lin.val_mul, Lin.val_s hv.1]
    exact simple hg hv x y
  | paired x y a b plus =>
    rw [rule]
    split
    next h =>
      simp only [Bool.and_eq_true, Lin.near_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hy,ha⟩,hb⟩,hya,hyb,hab⟩ := h
      obtain ⟨hm,hp⟩ := abs_le.mp (average_pair hn hg hv x hy ha hb hya hyb hab)
      cases plus <;> simp [Lin.val_s hv.1, Lin.val_f hn hv.1] <;> linarith only [hm,hp]
    next => simp
  | quadruple x y a b =>
    rw [rule]
    split
    next h =>
      simp only [Bool.and_eq_true, Lin.near_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hx,hy⟩,ha⟩,hb⟩,hxy,hya,hyb,hab⟩ := h
      simp [Lin.val_f hn hv.1]
      linarith only [averaged hn hg hv hx hy ha hb hxy hya hyb hab]
    next => simp

def sums : List (Rule × ℕ) → Lin
  | [] => []
  | (r,k) :: xs => Lin.mul k (rule r) ++ sums xs

theorem sums_nonneg (hn : 12 < side n) (hg : 0 ≤ g) (hv : Ground (box n g) v)
    (rs : List (Rule × ℕ)) : 0 ≤ Lin.val v (sums rs) := by
  induction rs with
  | nil => simp [sums]
  | cons t xs ih =>
    obtain ⟨r,k⟩ := t
    rw [sums, Lin.val_append, Lin.val_mul]
    exact add_nonneg (mul_nonneg (by positivity) (rule_nonneg hn hg hv r)) ih

end Bilayer.Dynamic.Flips
