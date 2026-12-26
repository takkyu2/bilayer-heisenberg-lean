module

public import Bilayer.Dynamic.Measures

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # A frame for averaging at every root of the bilayer -/

abbrev Frame := Bool × Bool × Bool

def turnCell (f : Frame) (x : Cell) :=
  let y := if f.1 then x.swap else x
  ((if f.2.1 then -y.1 else y.1), (if f.2.2 then -y.2 else y.2))

def orient (f : Frame) (x : Addr) : Addr := (turnCell f x.1,x.2)

def compose (f g : Frame) : Frame :=
  let z := if f.1 then g.2.swap else g.2
  (f.1 ^^ g.1,f.2.1 ^^ z.1,f.2.2 ^^ z.2)

def undo (f : Frame) : Frame := (f.1,if f.1 then f.2.swap else f.2)

theorem orient_comp (f g : Frame) (x : Addr) :
    orient f (orient g x) = orient (compose f g) x := by
  rcases f with ⟨_|_,_|_,_|_⟩ <;> rcases g with ⟨_|_,_|_,_|_⟩ <;>
    simp [orient,turnCell,compose]

theorem undo_orient (f : Frame) (x : Addr) :
    orient (undo f) (orient f x) = x := by
  rcases f with ⟨_|_,_|_,_|_⟩ <;> simp [undo,orient,turnCell]

def spins (f : Frame) : Equiv.Perm Frame where
  toFun v := compose v f
  invFun v := compose v (undo f)
  left_inv := show ∀ v, compose (compose v f) (undo f) = v from
    (by revert f; decide +kernel)
  right_inv := show ∀ v, compose (compose v (undo f)) f = v from
    (by revert f; decide +kernel)

@[simp] theorem orient_home (f : Frame) : orient f home = home := by
  simp [orient,home,turnCell]

@[simp] theorem orient_vertical (f : Frame) : orient f vertical = vertical := by
  simp [orient,vertical,turnCell]

theorem orient_join (f : Frame) (x y : Addr) :
    orient f (join x y) = join (orient f x) (orient f y) := by
  rcases f with ⟨_|_,_|_,_|_⟩ <;> simp [orient,join,turnCell,Prod.ext_iff,add_comm]

def shiftRoot (x : Addr) : Equiv.Perm (Mode n) where
  toFun i := place i x
  invFun i := place i (rev x)
  left_inv i := by simp [place,rev]
  right_inv i := by simp [place,rev]

abbrev Pose (n : ℕ) := Frame × Mode n

def view (p : Pose n) (x : Addr) : Mode n := place p.2 (orient p.1 x)

@[simp] theorem view_home (p : Pose n) : view p home = p.2 := by simp [view]

def reroot (x : Addr) : Equiv.Perm (Pose n) where
  toFun p := (p.1,shiftRoot (orient p.1 x) p.2)
  invFun p := (p.1,(shiftRoot (orient p.1 x)).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

def reorient (f : Frame) : Equiv.Perm (Pose n) := (spins f).prodCongr (Equiv.refl _)

theorem view_orient (p : Pose n) (f : Frame) (x : Addr) :
    view p (orient f x) = view (reorient f p) x := by
  rw [view,orient_comp]; rfl

theorem view_join (p : Pose n) (x y : Addr) :
    view p (join x y) = view (reroot x p) y := by
  rw [view,orient_join,place_join]; rfl

def Near (x : Addr) := Pauli.Patch.Inside 6 x.1

theorem orient_near {x : Addr} (h : Near x) (f : Frame) : Near (orient f x) := by
  rcases f with ⟨_|_,_|_,_|_⟩ <;>
    simp [Near,Pauli.Patch.Inside,orient,turnCell,and_comm] at h ⊢ <;> exact h

theorem view_inj (hn : 12 < side n) (p : Pose n) {x y : Addr} (hx : Near x) (hy : Near y) :
    view p x = view p y ↔ x = y := by
  refine ⟨fun h => ?_,congrArg _⟩
  simp only [view,place,Prod.mk.injEq,add_right_inj,Bool.xor_right_inj] at h
  have he : orient p.1 x = orient p.1 y := Prod.ext
    (Pauli.Patch.q_inj (box_large 0 hn) (orient_near hx _) (orient_near hy _) h.1) h.2
  simpa only [undo_orient] using congrArg (orient (undo p.1)) he

end Bilayer.Dynamic
