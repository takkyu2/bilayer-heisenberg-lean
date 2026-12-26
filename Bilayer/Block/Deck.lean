module

public import Bilayer.Block.Weights
public import Bilayer.Dynamic.Collect

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # The contribution of a patch to the local lower bound -/

def column (a : Chart Pin) (w : Mask4) :=
  Lin.compact (render a.atSite (evenForm [(1,w)]))

def columns (a : Chart Pin) (W : List Mask4) := W.map (column a)

def linear : List Lin → List ℤ → Lin
  | x::X, b::c => Lin.mul b x ++ linear X c
  | _,_ => []

theorem extend (a : Chart Pin) (u : Wave (box n g)) (z : ℤ) (w : Mask4) (K : Hamilton) :
    Lin.val u (render a.atSite (evenForm ((z,w)::K))) =
      z*Lin.val u (column a w) + Lin.val u (render a.atSite (evenForm K)) := by
  simp [column,evenForm,rename,render,List.flatMap_append]
  ring

theorem linear_rule {a : Chart Pin} {W : List Mask4} {X : List Lin}
    (hx : columns a W = X) (u : Wave (box n g)) (c : List ℤ) :
    Lin.val u (linear X c) = Lin.val u (render a.atSite (evenForm (mix W c))) := by
  subst X
  induction W generalizing c with
  | nil =>
    cases c <;> simp [columns,linear,mix,evenForm,render,rename]
  | cons w W ih =>
    cases c with
    | nil => simp [columns,linear,mix,evenForm,render,rename]
    | cons z c =>
      change Lin.val u (Lin.mul z (column a w) ++ linear (columns a W) c) =
        Lin.val u (render a.atSite (evenForm ((z,w)::mix W c)))
      rw [Lin.val_append,Lin.val_mul,ih,extend]

theorem linear_nonneg {a : Chart Pin} {W : List Mask4} {X : List Lin} {c : List ℤ}
    (hx : columns a W = X) (h : ∀ d, AtColor (mix W c) d)
    {u : Wave (box n g)} (hn : 12 < side n) (hu : mass u = 1) : 0 ≤ Lin.val u (linear X c) := by
  rw [linear_rule hx]
  exact render_nonneg a hn hu (middle_ok (all_colors h))

theorem columns_append (a : Chart Pin) (V W : List Mask4) :
    columns a (V++W) = columns a V ++ columns a W := List.map_append

end Bilayer.Block
