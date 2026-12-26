module

public import Bilayer.Reduction.Motion
public import Bilayer.Reduction.Twins
public import XXZ.DotsStencil

/-! Adapt the operator identities in XXZ.DotsStencil to a layer of the bilayer.
All geometry-independent encodings are shared with the single-layer proof. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
open Dots (Dye Stroke Tint Twins wall flipX flipY diag plus Pattern sgn cut cut_cons sgn_conj twist twist_conj factor)
open Dots.Dye

variable {w : World} {g : ℝ} {f : Cell → Cell}

def draw (w : World) (u : List Cell) : Pattern → Op (Vertex w.L)
  | [] => 0
  | (b,a)::s => sgn b • run w (u.zip a) + draw w u s

variable {s : Pattern} {u : List Cell} {n : ℕ} {b : Bool} {c : Bool × Tint}

theorem Lift.draw_move {e : Equiv.Perm (Vertex w.L)} (h : Lift w f e g)
    (hs : Dots.cut u.length b s) :
    MovesOp e (draw w u s) (factor g b • draw w (u.map f) s) := by
  induction s with
  | nil => intro v; simp [draw,show move e 0 = 0 from rfl]
  | cons c s ih =>
    obtain ⟨hl,hc,hs'⟩ := cut_cons.mp hs
    have hm := h.run_move (u.zip c.2)
    rw [List.map_snd_zip hl.le,hc,← List.zip_map_left] at hm
    rw [draw,draw,smul_add,smul_comm (factor _ _) (sgn _)]
    exact (MovesOp.smul _ hm).add (ih hs')

theorem draw_adj (hs : Dots.cut u.length b s) (hu : u.Nodup) :
    ∀ᶠ w in large, (draw w u s)ᴴ = draw w u s := by
  induction s with
  | nil => simp [draw]
  | cons c s ih =>
    obtain ⟨hl,_,hs'⟩ := cut_cons.mp hs
    filter_upwards [run_real (u.zip c.2) (by rw [List.map_fst_zip hl.ge]; exact hu),
      ih hs'] with w hw h'
    rw [draw,conjTranspose_add,conjTranspose_smul,Complex.star_def,sgn_conj,hw,h']

theorem draw_twins (hs : Dots.cut u.length b s) (hu : ∀ x ∈ u, 0 ≤ x.1) :
    ∀ᶠ w in large, Twins (mirror w.L) (draw w u s)
      (((-1:ℂ)^u.length) • draw w (u.map wall) s) := by
  induction s with
  | nil =>
    simp only [draw,smul_zero]
    exact Eventually.of_forall fun _ => Dots.Twins.zero _
  | cons c s ih =>
    obtain ⟨hl,_,hs'⟩ := cut_cons.mp hs
    have hh : ∀ x ∈ u.zip c.2, 0 ≤ x.1.1 := fun x hx => hu x.1 (List.of_mem_zip hx).1
    filter_upwards [twin_run _ hh,ih hs'] with w hw h'
    have he := (hw.smul (sgn c.1)).add h'
    rw [sgn_conj,List.length_zip,hl,min_self,smul_comm (sgn _)] at he
    rw [draw,draw,smul_add,List.zip_map_left]
    exact he

def art (w : World) (u : List Cell) (s : Pattern) :=
  Dots.twist u.length • draw w u s

theorem Lift.art_move {e : Equiv.Perm (Vertex w.L)} (h : Lift w f e g)
    (hs : Dots.cut u.length b s) :
    MovesOp e (art w u s) (factor g b • art w (u.map f) s) := by
  rw [art,art,List.length_map,smul_comm (factor _ _)]
  exact MovesOp.smul _ (h.draw_move hs)

theorem art_twins (hs : Dots.cut u.length b s) (hu : ∀ x ∈ u, 0 ≤ x.1) :
    ∀ᶠ w in large, Twins (mirror w.L) (art w u s)
      (art w (u.map wall) s) := by
  filter_upwards [draw_twins hs hu] with w hw
  simpa only [art,List.length_map,smul_smul,twist_conj] using hw.smul (Dots.twist u.length)

theorem art_adj (hs : Dots.cut u.length b s) (hu : u.Nodup) :
    ∀ᶠ w in large, (art w u s)ᴴ = ((-1:ℂ)^u.length) • art w u s := by
  filter_upwards [draw_adj hs hu] with w hw
  rw [art,conjTranspose_smul,Complex.star_def,hw,smul_smul]
  congr 1
  simpa [mul_comm] using congrArg (starRingEnd ℂ) (twist_conj u.length).symm

end XY.Square.Layers
