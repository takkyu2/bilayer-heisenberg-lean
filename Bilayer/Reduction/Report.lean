module

public import Bilayer.Reduction.Alias
public import XXZ.DotsReport

/-! Adapt the operator identities in XXZ.DotsReport to a layer of the bilayer.
All geometry-independent encodings are shared with the single-layer proof. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
open Dots (Dye Stroke Tint Twins wall flipX flipY diag plus Index Means Report sumR mulR testR)
open Dots.Dye

variable {w : World} {g : ℝ} {f : Cell → Cell}

variable {a b : Dots.Report}

def Comes (D : Dots.Index) (a : Dots.Report) (z : World → ℝ) :=
  ∀ᶠ w in large, Dots.Means (value D w) a (z w)

variable {D : Dots.Index} {u v : World → ℝ}

theorem Comes.add (ha : Comes D a u) (hb : Comes D b v) :
    Comes D (Dots.sumR a b) (fun w => u w + v w) := by
  filter_upwards [ha,hb] with w h h' using h.add h'

theorem Comes.mul (ha : Comes D a u) (x : ℤ) :
    Comes D (Dots.mulR x a) (fun w => (x:ℝ) * u w) :=
  ha.mono fun _ h => h.mul x

theorem Comes.test {c : Bool} (ha : c = true → Comes D a u) : Comes D (Dots.testR c a) u := by
  by_cases h : c = true
  · exact (ha h).mono fun _ hw => Dots.Means.test fun _ => hw
  exact Eventually.of_forall fun _ => Dots.Means.test fun h' => False.elim (h h')

end XY.Square.Layers
