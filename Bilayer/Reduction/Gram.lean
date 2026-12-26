module

public import Bilayer.Reduction.Shapes
public import XXZ.DotsBilinear

/-! Adapt the operator identities in XXZ.DotsBilinear to a layer of the bilayer.
All geometry-independent encodings are shared with the single-layer proof. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
open Dots (Dye Stroke Tint Twins wall flipX flipY diag plus Fit Near Tile push Form Accept bil bil_add expand lin_adj)
open Dots.Dye

variable {w : World} {g : ℝ} {f : Cell → Cell}

def PSD (r : Bool) (q : World → Form Dots.Tile) : Prop :=
  ∀ (l : List (Dots.Tile × ℤ)), (∀ a ∈ l, Accept r a.1) →
    ∀ᶠ w in large, 0 ≤ bil l l (q w)

theorem psd_gram (r : Bool) (c) : PSD r (fun w A B => gram w A B c) := by
  intro l _
  apply Eventually.of_forall
  intro w
  let F := fun A => part w A c
  have hh := Dots.expand w.ψ l (fun A => (F A)ᴴ) F
  rw [← lin_adj,ev_square,Complex.ofReal_re] at hh
  exact hh ▸ mass_nonneg _

theorem psd_sum {r : Bool} {q k : World → Form Dots.Tile} (hq : PSD r q) (hk : PSD r k) :
    PSD r (fun w a b => q w a b + k w a b) := by
  intro l hl
  filter_upwards [hq l hl,hk l hl] with w hw h'
  rw [bil_add]
  exact add_nonneg hw h'

theorem psd_full : PSD false full :=
  psd_sum (psd_sum (psd_gram _ _) (psd_gram _ _)) (psd_gram _ _)

end XY.Square.Layers
