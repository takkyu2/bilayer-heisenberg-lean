module

public import Bilayer.Reduction.Fold
public import XXZ.DotsAxes

/-! Adapt the operator identities in XXZ.DotsAxes to a layer of the bilayer.
All geometry-independent encodings are shared with the single-layer proof. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
open Dots (Dye Stroke Tint Twins wall flipX flipY diag plus push push_comp code odd Mode sign sign_sq)
open Dots.Dye

variable {w : World} {g : ℝ} {f : Cell → Cell}

theorem keepX : Preserves false (base false) flipX :=
  keep (fun x => by simp [flipX]) Motion.horizontal

theorem keepY : Preserves false (base false) flipY :=
  keep (fun x => by simp [flipY]) Motion.vertical

theorem keepD : Preserves false (base false) Dots.diag :=
  keep (fun x => by simp [Dots.diag]) Motion.diagonal

theorem keepWall : Preserves true (base true) flipY := by
  refine ⟨keepY.sq,?_,?_⟩
  · intro A ha
    refine ⟨ha.1.push_ok keepY.sq.injective,fun _ x hx => ?_⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact ha.2 rfl y hy
  intro w A B ha hb
  have he : push wall (push flipY B) = push flipY (push wall B) := by
    rw [push_comp,push_comp]; rfl
  simp only [base,ite_true,he,(Motion.vertical w).full_move ha.1 (hb.1.push_ok inj_wall)]
  simp [Dots.code,odd,push]

def axes (s t : ℤ) := projectQ (projectQ (base false) flipX s) flipY t

theorem axes_law {s t : ℤ} (hs : s*s = 1) (ht : t*t = 1) : Law false (axes s t) :=
  ((base_law _).fold keepX hs).fold (keepY.fold keepX (fun _ => rfl) _) ht

theorem keepDiag (s : ℤ) : Preserves false (axes s s) Dots.diag := by
  refine ⟨keepD.sq,keepD.ok,?_⟩
  intro w A B ha hb
  have hx (u) : push flipX (push Dots.diag u) = push Dots.diag (push flipY u) := by
    rw [push_comp,push_comp]; rfl
  have hy (u) : push flipY (push Dots.diag u) = push Dots.diag (push flipX u) := by
    rw [push_comp,push_comp]; rfl
  have hxy (u) : push flipY (push flipX u) = push flipX (push flipY u) := by
    rw [push_comp,push_comp]; rfl
  simp only [axes,projectQ,hx,hy,hxy,keepD.both w ha hb,keepD.both w ha (keepX.ok hb),
    keepD.both w ha (keepY.ok hb),keepD.both w ha (keepX.ok (keepY.ok hb))]
  ring

def form : Mode → Kernel
  | .half b => projectQ (base true) flipY (Dots.sign b)
  | .skew => axes (-1) 1
  | .both b d => projectQ (axes (Dots.sign b) (Dots.sign b)) Dots.diag (Dots.sign d)

theorem proj_law (p : Mode) : Law p.rp (form p) := by
  cases p with
  | half b => exact (base_law _).fold keepWall (sign_sq b)
  | skew => exact axes_law (by decide) (by decide)
  | both b d =>
    exact (axes_law (sign_sq b) (sign_sq b)).fold (keepDiag _) (sign_sq d)

end XY.Square.Layers
