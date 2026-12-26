module

public import Bilayer.Duplex.Axes
public import XXZ.DotsImages

/-! Layer-even and layer-odd characters, including the axial reflection form. -/
@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
set_option maxHeartbeats 900000

open Dots (Mode Lin push wall flipX)

def four (s t : ℤ) (B : Dots.Tile) : Lin Dots.Tile :=
  [(B,1),(push flipX B,s),(push vertical B,t),(push flipX (push vertical B),t*s)]

def twice (l : Bool) (r : Dots.Tile → Lin Dots.Tile) (B : Dots.Tile) : Lin Dots.Tile :=
  r B ++ (r (push swap B)).map fun a => (a.1,Dots.sign l*a.2)

def images (l : Bool) : Mode → Dots.Tile → Lin Dots.Tile
  | .half b, B => twice l (fun X => [(push wall X,1),
      (push wall (push vertical X),Dots.sign b)]) B
  | .skew, B => twice l (four (-1) 1) B
  | .both b c, B =>
      let q := twice l (four (Dots.sign b) (Dots.sign b))
      q B ++ (q (push turn B)).map fun a => (a.1,Dots.sign c*a.2)

set_option maxHeartbeats 3000000 in
theorem orbit_form (l : Bool) (m : Dots.Mode) (w A B) :
    form l m w A B =
      (Dots.parity m.rp (Dots.odd A) (Dots.odd B):ℝ) * Dots.val (full w A) (images l m B) := by
  cases m
  · simp [form,projectQ,base,Dots.parity,Dots.Mode.rp,Dots.code,Dots.odd,Dots.push,images,twice,Dots.val]
    split_ifs <;> ring
  · simp [form,axes,projectQ,base,Dots.Mode.rp,Dots.parity,images,twice,four,Dots.val]; ring
  · simp [form,axes,projectQ,base,Dots.Mode.rp,Dots.parity,images,twice,four,Dots.val]; ring


end XY.Square.Layers.Both
