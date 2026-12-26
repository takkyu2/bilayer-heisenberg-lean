module

public import Bilayer.Reduction.Report
public import XXZ.DotsBound

/-! Adapt the operator identities in XXZ.DotsBound to a layer of the bilayer.
All geometry-independent encodings are shared with the single-layer proof. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
open Dots (Dye Stroke Tint Twins wall flipX flipY diag plus unpack endpoint_length Means TableSum normSum means_blank means_mono)
open Dots.Dye

variable {w : World} {g : ℝ} {f : Cell → Cell}

theorem value_bound (D : Dots.Index) (w : World) (i) :
    |value D w i| ≤ 3^(D i%16) := by
  simpa only [value,Dots.unpack,Dots.endpoint_length] using moment_bound w (Dots.unpack (D i))

theorem l1 (D : Dots.Index) (f) (n : ℕ) (w) :
    ∃ z, Dots.Means (value D w) (Dots.TableSum f n) z ∧ z ≤ Dots.normSum D f n := by
  induction n with
  | zero => exact ⟨0,Dots.means_blank,by simp [Dots.normSum]⟩
  | succ n ih =>
    obtain ⟨v,hv,he⟩ := ih
    refine ⟨_,(Dots.means_mono n (f n)).add hv,?_⟩
    change (f n:ℝ)*value D w n + v ≤ ((Int.natAbs (f n) * 3^(D n%16) + Dots.normSum D f n:ℕ):ℝ)
    push_cast
    apply add_le_add _ he
    apply (le_abs_self _).trans
    rw [abs_mul,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact mul_le_mul_of_nonneg_left (value_bound ..) (abs_nonneg _)

def target (w : World) : ℝ := -(ev w.ψ (link w 0 (step true))).re / 4

theorem unit_near {D : Dots.Index} (hd : Dots.unpack (D 1) = [(0,step true)]) (w) :
    value D w 1 = -4 * target w := by
  simp only [value,hd,moment,chain,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,Matrix.mul_one,target]
  ring

end XY.Square.Layers
