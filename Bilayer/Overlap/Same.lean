module

public import Bilayer.Overlap.Refine
public import Bilayer.Slices.Error

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Overlap
open Function Translation Compact Weighted

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {L : Records} {T U : Rows}

open Slices
/-! # Congruence after replacing prices

Both the projection on low degrees and the integer certificates for the
retained summands ignore the cost field. -/

inductive Same : Plan → Plan → Prop
  | nil : Same [] []
  | cons {j : ℕ} {T : Rows} {f g : Units → ℕ} {V W : Plan} (h : Same V W) :
    Same (⟨j,T,f⟩ :: V) (⟨j,T,g⟩ :: W)

theorem Same.id (V : Plan) : Same V V := by
  induction V with
  | nil => exact .nil
  | cons a V ih => exact .cons ih

theorem Same.append {X Y : Plan} (h : Same V W) (k : Same X Y) :
    Same (V ++ X) (W ++ Y) := by
  induction h with
  | nil => exact k
  | cons _ ih => exact .cons ih

theorem Same.ap (h : Same V W) {F G : Item → Item}
    (hf : ∀ j T f g, (F ⟨j,T,f⟩).deg = (G ⟨j,T,g⟩).deg ∧
                     (F ⟨j,T,f⟩).rows = (G ⟨j,T,g⟩).rows) :
    Same (V.map F) (W.map G) := by
  induction h with
  | nil => exact .nil
  | @cons j T f g V W _ ih =>
    obtain ⟨hd,hr⟩ := hf j T f g
    cases he : F ⟨j,T,f⟩
    cases he' : G ⟨j,T,g⟩
    rw [List.map_cons,List.map_cons, he, he']
    simp only [he,he'] at hd hr
    subst_vars
    exact .cons ih

theorem Same.cross {X Y : Plan} (h : Same V W) (k : Same X Y) {F : Item → Item → Item}
    (hf : ∀ j T f g i U p q, (F ⟨j,T,f⟩ ⟨i,U,p⟩).deg = (F ⟨j,T,g⟩ ⟨i,U,q⟩).deg ∧
                              (F ⟨j,T,f⟩ ⟨i,U,p⟩).rows = (F ⟨j,T,g⟩ ⟨i,U,q⟩).rows) :
    Same (couple F V X) (couple F W Y) := by
  induction h with
  | nil => exact .nil
  | @cons j T f g V W _ ih =>
    exact (k.ap (F:=F ⟨j,T,f⟩) (G:=F ⟨j,T,g⟩) (hf j T f g)).append ih

theorem Same.neg (h : Same V W) : Same (flipSign V) (flipSign W) :=
  h.ap (fun _ _ _ _ => ⟨rfl,rfl⟩)
theorem Same.turn (h : Same V W) : Same (rotateEnds V) (rotateEnds W) :=
  h.ap (fun _ _ _ _ => ⟨rfl,rfl⟩)
theorem Same.cut (h : Same V W) : Same (cutZ V) (cutZ W) :=
  h.ap (fun _ _ _ _ => ⟨rfl,rfl⟩)
theorem Same.mul {X Y : Plan} (h : Same V W) (k : Same X Y) :
    Same (timesPlan V X) (timesPlan W Y) :=
  h.cross (F:=timesItem) k (by intros; exact ⟨rfl,rfl⟩)

theorem Same.hop (h : Same V W) : Same (hops V) (hops W) := by
  induction h with
  | nil => exact .nil
  | @cons j T f g V W h ih =>
    exact .cons ((h.ap (F:=around ⟨j,T,f⟩) (G:=around ⟨j,T,g⟩) (by intros; exact ⟨rfl,rfl⟩)).append ih)

theorem Same.keep (h : Same V W) (p : ℕ → Bool) :
    Same (V.filter (fun a => p a.deg)) (W.filter (fun a => p a.deg)) := by
  induction h with
  | nil => exact .nil
  | cons _ ih =>
    simp only [List.filter_cons]
    split
    · exact .cons ih
    exact ih

theorem Same.take (h : Same V W) (b q : ℕ) :
    Same (votes b q V) (votes b q W) := by
  induction h generalizing q with
  | nil => exact .nil
  | cons _ ih =>
    rw [votes,votes]
    split
    · exact .cons (ih _)
    exact ih _

theorem Same.retain (h : Same V W) (m q : ℕ) :
    Same (Slices.retain m q V) (Slices.retain m q W) :=
  (h.keep (fun j => Nat.ble j m)).take 1 q

theorem Same.rows (h : Same V W) (j : ℕ) : layerRows j V = layerRows j W := by
  induction h with
  | nil => rfl
  | cons _ ih =>
    simp only [layerRows,List.flatMap_cons] at ih ⊢
    rw [ih]

theorem Same.panels (h : Same V W) (L : Records) (j : ℕ) :
    panels L V j = panels L W j := by
  simp only [Weighted.panels,blocks]
  congr 1
  induction h with
  | nil => rfl
  | cons _ ih =>
    simp only [realize,List.map_cons,List.filter_cons,Item.atRate] at ih ⊢
    split <;> simp only [List.map_cons,ih]

theorem same_reprice (V : Plan) : Same (reprice V) V := by
  induction V with
  | nil => exact .nil
  | cons a V ih => exact .cons ih

end Bilayer.Triplet.Cluster.Diagram.Overlap
