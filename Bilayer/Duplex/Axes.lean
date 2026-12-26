module

public import Bilayer.Duplex.Fold
public import XXZ.DotsAxes

/-! Axes for operators on both layers, adapted from Bilayer.Reduction.Axes. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
open Dots (Dye Stroke Tint Twins wall flipX plus push push_comp code odd Mode sign sign_sq)
open Dots.Dye

variable {w : World} {g : ℝ} {f : Cell → Cell}

theorem keepX : Preserves false (base false) flipX :=
  keep (fun x => by simp [flipX]) Motion.horizontal

theorem keepY : Preserves false (base false) vertical :=
  keep (fun x => by obtain ⟨p,l,rfl⟩ := cases_site x; simp [Dots.flipY]) Motion.reflect

theorem keepD : Preserves false (base false) turn :=
  keep (fun x => by obtain ⟨p,l,rfl⟩ := cases_site x; simp [Dots.diag]) Motion.diagonal

theorem keepWall : Preserves true (base true) vertical := by
  refine ⟨keepY.sq,?_,?_⟩
  · intro A ha
    refine ⟨ha.1.push_ok keepY.sq.injective,fun _ x hx => ?_⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact ha.2 rfl y hy
  intro w A B ha hb
  have he : push wall (push vertical B) = push vertical (push wall B) := by
    rw [push_comp,push_comp]
    rfl
  simp only [base,ite_true,he,(Motion.reflect w).full_move ha.1 (hb.1.push_ok inj_wall)]
  simp [Dots.code,odd,push]

def axes (s t : ℤ) := projectQ (projectQ (base false) flipX s) vertical t

theorem axes_law {s t : ℤ} (hs : s*s = 1) (ht : t*t = 1) : Law false (axes s t) :=
  ((base_law _).fold keepX hs).fold (keepY.fold keepX (by
    intro x
    obtain ⟨p,l,rfl⟩ := cases_site x
    simp; rfl) _) ht

theorem keepDiag (s : ℤ) : Preserves false (axes s s) turn := by
  refine ⟨keepD.sq,keepD.ok,?_⟩
  intro w A B ha hb
  have hx (u) : push flipX (push turn u) = push turn (push vertical u) := by
    rw [push_comp,push_comp]
    congr 1
    ext1 x
    obtain ⟨p,l,rfl⟩ := cases_site x
    simp only [Function.comp_apply,turn_join,vertical_join,flip_join]
    rfl
  have hy (u) : push vertical (push turn u) = push turn (push flipX u) := by
    rw [push_comp,push_comp]
    congr 1
    ext1 x
    obtain ⟨p,l,rfl⟩ := cases_site x
    simp only [Function.comp_apply,turn_join,vertical_join,flip_join]
    rfl
  have hxy (u) : push vertical (push flipX u) = push flipX (push vertical u) := by
    rw [push_comp,push_comp]
    rfl
  simp only [axes,projectQ,hx,hy,hxy,keepD.both w ha hb,keepD.both w ha (keepX.ok hb),
    keepD.both w ha (keepY.ok hb),keepD.both w ha (keepX.ok (keepY.ok hb))]
  ring


theorem keepSwap : Preserves false (base false) swap :=
  keep (fun x => by obtain ⟨p,l,rfl⟩ := cases_site x; simp) Motion.interchange

theorem keepWallSwap : Preserves true (base true) swap := by
  refine ⟨keepSwap.sq,?_,?_⟩
  · intro A ha
    refine ⟨ha.1.push_ok keepSwap.sq.injective,fun _ x hx => ?_⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨p,l,rfl⟩ := cases_site y
    rw [swap_join]; exact ha.2 rfl (join p l) hy
  intro w A B ha hb
  have he : push wall (push swap B) = push swap (push wall B) := by
    rw [push_comp,push_comp]
    rfl
  simp only [base,ite_true,he,(Motion.interchange w).full_move ha.1 (hb.1.push_ok inj_wall)]
  simp [Dots.code,odd,push]


theorem swap_axes (s t) : Preserves false (axes s t) swap := by
  have hx : Function.Commute swap flipX := by
    intro x; obtain ⟨p,l,rfl⟩ := cases_site x; simp
  have hy : Function.Commute swap vertical := by
    intro x; obtain ⟨p,l,rfl⟩ := cases_site x; simp
  have hc : Function.Commute vertical flipX := fun _ => rfl
  exact (keepSwap.fold keepX hx s).fold (keepY.fold keepX hc _) hy t

def form (l : Bool) : Mode → Kernel
  | .half b => projectQ (projectQ (base true) vertical (Dots.sign b)) swap (Dots.sign l)
  | .skew => projectQ (axes (-1) 1) swap (Dots.sign l)
  | .both b d => projectQ
      (projectQ (axes (Dots.sign b) (Dots.sign b)) swap (Dots.sign l)) turn (Dots.sign d)

theorem proj_law (l : Bool) (p : Mode) : Law p.rp (form l p) := by
  cases p with
  | half b =>
    have h : Function.Commute swap vertical := by
      intro x; obtain ⟨p,z,rfl⟩ := cases_site x; simp
    exact ((base_law _).fold keepWall (sign_sq b)).fold
      (keepWallSwap.fold keepWall h _) (sign_sq l)
  | skew => exact (axes_law (by decide) (by decide)).fold (swap_axes _ _) (sign_sq l)
  | both b d =>
    have h : Function.Commute turn swap := by
      intro x; obtain ⟨p,z,rfl⟩ := cases_site x; simp
    exact ((axes_law (sign_sq b) (sign_sq b)).fold (swap_axes _ _) (sign_sq l)).fold
      ((keepDiag _).fold (swap_axes _ _) h _) (sign_sq d)


end XY.Square.Layers.Both
