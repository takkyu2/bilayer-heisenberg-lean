module

public import Bilayer.Twelve.Weights
public import Bilayer.Dynamic.Collect

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block.Twelve
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # The contribution of a patch to the local lower bound -/

variable {full : Bool}

def column (full : Bool) (a : Chart Pin) (w : Mask4) :=
  Lin.compact (render a.atSite (evenForm full [(1,w)]))

def columns (full : Bool) (a : Chart Pin) (W : List Mask4) := W.map (column full a)

def linear : List Lin → List ℤ → Lin
  | x::X, b::c => Lin.mul b x ++ linear X c
  | _,_ => []

theorem extend (full : Bool) (a : Chart Pin) (u : Wave (box n g)) (z : ℤ) (w : Mask4) (K : Hamilton) :
    Lin.val u (render a.atSite (evenForm full ((z,w)::K))) =
      z*Lin.val u (column full a w) + Lin.val u (render a.atSite (evenForm full K)) := by
  cases full <;> simp [column,evenForm,paired,rename,render,List.flatMap_append] <;> ring

theorem linear_rule {a : Chart Pin} {W : List Mask4} {X : List Lin}
    (hx : columns full a W = X) (u : Wave (box n g)) (c : List ℤ) :
    Lin.val u (linear X c) = Lin.val u (render a.atSite (evenForm full (mix W c))) := by
  subst X
  induction W generalizing c with
  | nil =>
    cases c <;> cases full <;> simp [columns,linear,mix,evenForm,paired,render,rename]
  | cons w W ih =>
    cases c with
    | nil => cases full <;> simp [columns,linear,mix,evenForm,paired,render,rename]
    | cons z c =>
      change Lin.val u (Lin.mul z (column full a w) ++ linear (columns full a W) c) =
        Lin.val u (render a.atSite (evenForm full ((z,w)::mix W c)))
      rw [Lin.val_append,Lin.val_mul,ih,extend]

theorem linear_nonneg {a : Chart Pin} {W : List Mask4} {X : List Lin} {c : List ℤ}
    (hx : columns full a W = X) (h : AllColors full (mix W c))
    {u : Wave (box n g)} (hn : 12 < side n) (hu : mass u = 1) : 0 ≤ Lin.val u (linear X c) := by
  rw [linear_rule hx]
  exact render_nonneg a hn hu (middle_ok (all_colors h))

theorem columns_append (full : Bool) (a : Chart Pin) (V W : List Mask4) :
    columns full a (V++W) = columns full a V ++ columns full a W := List.map_append

end Bilayer.Block.Twelve
