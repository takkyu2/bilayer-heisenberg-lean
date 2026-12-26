module

public import Bilayer.Reduction.Matching
public import XXZ.DotsAlias

/-! Adapt the operator identities in XXZ.DotsAlias to a layer of the bilayer.
All geometry-independent encodings are shared with the single-layer proof. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
open Dots (Dye Stroke Tint Twins wall flipX flipY diag plus toggle action Index unpack address source consistent Names)
open Dots.Dye

variable {w : World} {g : ℝ} {f : Cell → Cell}

theorem toggled {g : Cell → Cell} (h : Motion w g) (b) : Motion w (Dots.toggle g b) := by
  cases b
  · exact Motion.id _
  exact h

theorem moved (w a) : Motion w (Dots.action a) :=
  (Motion.translate w _).comp ((toggled (Motion.horizontal w) _).comp
    ((toggled (Motion.vertical w) _).comp (toggled (Motion.diagonal w) _)))

def value (D : Dots.Index) (w : World) (i : ℕ) := moment w (Dots.unpack (D i))

theorem alias_ok {D a} (h : Dots.consistent D a) :
    ∀ᶠ w in large, moment w (Dots.unpack (Dots.source a)) = value D w (Dots.address a) := by
  simp only [Dots.consistent,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at h
  filter_upwards [perm_moment h.2 h.1] with w hw
  rw [hw,(moved w _).carry_ev]; rfl

theorem name_eq {d : Dots.Names} {i : ℕ} (h : i < d.size) :
    ∀ᶠ w in large, moment w (Dots.unpack (Dots.source (d.key i))) = value d.D w (Dots.address (d.key i)) :=
  alias_ok (d.valid _ (Nat.zero_le _) (by omega))

end XY.Square.Layers
