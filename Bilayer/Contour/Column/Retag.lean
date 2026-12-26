module

public import Bilayer.Contour.Column.Folio

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Stamp.Packets.Folio

open Diagram Diagram.Compact

/-! Neither the sorting key nor the equality test for adjacent supports
looks at the coefficient. We can therefore transport a routing certificate
by checking the same row transformation before and after grouping. -/

def adjust (f : Row → ℤ) (e : Row) : Row := (f e, e.2)

private theorem sorted_map {α : Type} (key : α → ℕ) (F : α → α)
    (he : ∀ a, key (F a) = key a) (m : ℕ) (l : List α) :
    arrange key m (l.map F) = (arrange key m l).map F := by
  induction m generalizing l with
  | zero => rw [arrange,arrange]
  | succ m ih =>
    cases l with
    | nil => rfl
    | cons a l =>
      simp only [List.map_cons,arrange,List.filter_map,Function.comp_def,he,ih,List.map_append]

theorem sort_adjust (f : Row → ℤ) (T : Rows) :
    Loops.sortedRows (T.map (adjust f)) = (Loops.sortedRows T).map (adjust f) := by
  let F := fun e : ℕ × Row => (e.1,adjust f e.2)
  have H := sorted_map Prod.fst F (fun _ => rfl) 72 (T.map fun e => (Loops.tag e,e))
  refine Eq.trans ?_ ((congrArg (List.map Prod.snd) H).trans ?_)
  · simp only [Loops.sortedRows,List.map_map,Function.comp_def,F,Loops.tag,adjust]
  · simp only [Loops.sortedRows,List.map_map,Function.comp_def,F]

theorem put_adjust (f : Row → ℤ) (e : Row) (S : List Rows) :
    Loops.putRow (adjust f e) (S.map (List.map (adjust f))) =
      (Loops.putRow e S).map (List.map (adjust f)) := by
  cases S with
  | nil => rfl
  | cons L S =>
    cases L with
    | nil => rfl
    | cons a l =>
      by_cases h : Loops.equal (Loops.vector e.2) (Loops.vector a.2) = true <;>
        simp [Loops.putRow,adjust,h]

theorem group_adjust (f : Row → ℤ) (T : Rows) :
    Loops.groups (T.map (adjust f)) = (Loops.groups T).map (List.map (adjust f)) := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    change Loops.putRow (adjust f e) (Loops.groups (T.map (adjust f))) =
      (Loops.putRow e (Loops.groups T)).map (List.map (adjust f))
    rw [ih,put_adjust]

theorem same_iff_eq (A B : List Rows) : same A B ↔ A = B := by
  refine ⟨identified,?_⟩
  rintro rfl
  induction A with
  | nil => rfl
  | cons a A ih => simp only [same,eqRows_iff,ih,Bool.and_eq_true,and_self]

theorem reroute {A B : Rows} {U V : List Rows} (f : Row → ℤ)
    (original : same (Loops.groups (Loops.sortedRows A)) U)
    (before : eqRows (A.map (adjust f)) B)
    (after : same (U.map (List.map (adjust f))) V) :
    same (Loops.groups (Loops.sortedRows B)) V := by
  rw [same_iff_eq,← (eqRows_iff ..).mp before,sort_adjust,group_adjust,identified original]
  exact identified after

end Bilayer.Triplet.Cluster.Stamp.Packets.Folio
