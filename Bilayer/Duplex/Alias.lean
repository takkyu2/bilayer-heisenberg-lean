module

public import Bilayer.Duplex.Matching
public import XXZ.DotsAlias

/-! Alias for operators on both layers, adapted from Bilayer.Reduction.Alias. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
open Dots (Dye Stroke Tint Twins wall flipX flipY diag plus toggle action Index unpack address source consistent Names)
open Dots.Dye

variable {w : World} {g : ℝ} {f : Cell → Cell}

theorem toggled {g : Cell → Cell} (h : Motion w g) (b) : Motion w (Dots.toggle g b) := by
  cases b
  · exact Motion.id _
  exact h

def includeCell (mixed : Bool) (p : Cell) : Cell :=
  if mixed then p else join p false

def mark (b : Bool) (k : ℕ) := Nat.add (Nat.mul 2 k) (if b then 1 else 0)

def readPairs (k : ℕ) :=
  Dots.carry (includeCell (decide (k%2 = 1))) (Dots.unpack (k/2))

theorem read_mark (b k) :
    readPairs (mark b k) = Dots.carry (includeCell b) (Dots.unpack k) := by
  have h : mark b k / 2 = k := by cases b <;> simp [mark] <;> omega
  have h' : decide (mark b k % 2 = 1) = b := by cases b <;> simp [mark] <;> omega
  rw [readPairs,h,h']

def value (D : Dots.Index) (w : World) (i : ℕ) := moment w (readPairs (D i))

def action2 (x : ℕ) :=
  drift (Dots.pixel ((x/128)%1024)) ∘ Dots.toggle swap (x.testBit 217) ∘
    Dots.toggle flipX (x.testBit 4) ∘ Dots.toggle vertical (x.testBit 5) ∘
    Dots.toggle turn (x.testBit 6)

theorem moved (w x) : Motion w (action2 x) :=
  (Motion.translate w _).comp ((toggled (Motion.interchange w) _).comp
    ((toggled (Motion.horizontal w) _).comp ((toggled (Motion.reflect w) _).comp
      (toggled (Motion.diagonal w) _))))


end XY.Square.Layers.Both
