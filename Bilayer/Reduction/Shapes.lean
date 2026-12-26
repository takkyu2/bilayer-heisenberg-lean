module

public import Bilayer.Reduction.Stencil
public import XXZ.DotsShapes

/-! Adapt the operator identities in XXZ.DotsShapes to a layer of the bilayer.
All geometry-independent encodings are shared with the single-layer proof. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
open Dots (Dye Stroke Tint Twins wall flipX flipY diag plus row Fit Near Tile push factor factor_conj factor_sq)
open Dots.Dye

variable {w : World} {g : ℝ} {f : Cell → Cell}

def part (w : World) (A : Dots.Tile) (c : Dye) := art w A.2 (Dots.row A.1 A.2.length c)

variable {A B : Dots.Tile}

theorem Lift.part_move {e : Equiv.Perm (Vertex w.L)} (h : Lift w f e g) (ha : Fit A) (c) :
    MovesOp e (part w A c) (factor g (c != z) • part w (push f A) c) := by
  simpa only [part,push,List.length_map] using h.art_move (ha.cut_ok c)

theorem part_twins (ha : Fit A) (hn : Dots.Near A) (c) :
    ∀ᶠ w in large, Twins (mirror w.L) (part w A c) (part w (push wall A) c) := by
  simpa only [part,push,List.length_map] using art_twins (ha.cut_ok c) hn

theorem part_adj (ha : Fit A) (c) :
    ∀ᶠ w in large, (part w A c)ᴴ = ((-1:ℂ)^A.2.length) • part w A c :=
  art_adj (ha.cut_ok c) ha.2

def gram (w : World) (A B : Dots.Tile) (c) := (ev w.ψ ((part w A c)ᴴ * part w B c)).re
def full (w : World) (A B : Dots.Tile) := gram w A B x + gram w A B y + gram w A B z

theorem gram_swap (w : World) (A B : Dots.Tile) (c) : gram w A B c = gram w B A c := by
  have h := congrArg Complex.re (ev_adjoint w.ψ ((part w A c)ᴴ * part w B c))
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Complex.conj_re] at h
  exact h.symm

theorem full_swap (w : World) (A B) : full w A B = full w B A := by
  unfold full
  simp only [gram_swap w A B]

theorem Motion.full_move (h : Motion w f) (ha : Fit A) (hb : Fit B) :
    full w (push f A) (push f B) = full w A B := by
  obtain ⟨e,g,he⟩ := h.lift
  have hc (c) : gram w (push f A) (push f B) c = gram w A B c := by
    have hb' (u v) : br (move e u) (move e v) = br u v :=
      Equiv.sum_comp (actConfig e) (fun σ => conj (u σ) * v σ)
    have hd := hb' (part w A c *ᵥ w.ψ) (part w B c *ᵥ w.ψ)
    rw [← he.part_move ha c,← he.part_move hb c,he.fixed,br_mul,br_mul,
      conjTranspose_smul,Complex.star_def,factor_conj,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,factor_sq he.unit,one_smul] at hd
    exact congrArg Complex.re hd
  simp only [full,hc]

end XY.Square.Layers
