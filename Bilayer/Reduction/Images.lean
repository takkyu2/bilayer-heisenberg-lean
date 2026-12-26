module

public import Bilayer.Reduction.Entry
public import Bilayer.Reduction.Axes
public import XXZ.DotsImages

/-! Adapt the operator identities in XXZ.DotsImages to a layer of the bilayer.
All geometry-independent encodings are shared with the single-layer proof. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
open Dots (Dye Stroke Tint Twins wall flipX flipY diag plus Mode parity odd val orbit push code quartet Names each tile means_blank projectRow Ready Column)
open Dots.Dye

variable {w : World} {g : ℝ} {f : Cell → Cell}

theorem orbit_form (m : Dots.Mode) (w A B) :
    form m w A B =
      (Dots.parity m.rp (Dots.odd A) (Dots.odd B):ℝ) * Dots.val (full w A) (Dots.orbit m B) := by
  cases m
  · simp [form,projectQ,base,Dots.parity,Dots.Mode.rp,Dots.code,Dots.odd,Dots.push,Dots.orbit,Dots.val]; split_ifs <;> ring
  · simp [form,axes,projectQ,base,Dots.Mode.rp,Dots.parity,Dots.orbit,Dots.quartet,Dots.val]; ring
  · simp [form,axes,projectQ,base,Dots.Mode.rp,Dots.parity,Dots.orbit,Dots.quartet,Dots.val]; ring

variable {m : Dots.Mode} {a b : Dots.Column}

theorem each_ok (d : Dots.Names) (R H X l i) :
    Comes d.D (Dots.each d R H X l i)
      (fun w => Dots.val (full w (Dots.tile X)) (l.map fun x => (Dots.tile x.1,x.2))) := by
  induction l generalizing i with
  | nil => exact Eventually.of_forall fun _ => Dots.means_blank
  | cons b l ih => exact ((use_ok d R X b.1 (H i)).mul b.2).add (ih (i+1))

theorem projected (d : Dots.Names) (R H i) (ha : Dots.Ready m a) (hb : Dots.Ready m b) :
    Comes d.D (Dots.projectRow d R H m a b i) (fun w => form m w a.info b.info) := by
  filter_upwards [each_ok d R H a.key b.turns i] with w hw
  rw [orbit_form,← hb.turns,← hb.equal,← ha.equal]
  simp only [Dots.projectRow,cond_eq_ite,beq_iff_eq]
  split
  · rename_i he
    rw [he,Int.cast_zero,zero_mul]
    exact Dots.means_blank
  exact hw.mul _

end XY.Square.Layers
