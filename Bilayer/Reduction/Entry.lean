module

public import Bilayer.Reduction.Report
public import Bilayer.Reduction.Sparse
public import XXZ.DotsEntry

/-! Adapt the operator identities in XXZ.DotsEntry to a layer of the bilayer.
All geometry-independent encodings are shared with the single-layer proof. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
open Dots (Dye Stroke Tint Twins wall flipX flipY diag plus Names applyKey unpack means_mono Lin Pairs collectKeys small val picture carry means_blank matchKey match_eq Rule entry tile picture_inj tile_eq useRule)
open Dots.Dye

variable {w : World} {g : ℝ} {f : Cell → Cell}

theorem key_ok (d : Dots.Names) (k y : ℕ) (c : ℤ) :
    Comes d.D (Dots.applyKey d k y c) (fun w => (c:ℝ)*moment w (Dots.unpack k)) := by
  apply Comes.test
  intro h
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  filter_upwards [name_eq (d:=d) h.1] with w hw
  rw [← h.2,hw]
  exact Dots.means_mono _ _

theorem collect_ok (d : Dots.Names) (p n : ℕ) (l : Dots.Lin (Dots.Pairs ℕ)) (k)
    (h : l.all fun x => Dots.small n x.1) :
    Comes d.D (Dots.collectKeys d p l k) (fun w => Dots.val (fun u => moment w (Dots.carry (Dots.picture p n) u)) l) := by
  induction l generalizing k with
  | nil => exact Eventually.of_forall fun _ => Dots.means_blank
  | cons a l ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have he := key_ok d (Dots.matchKey p a.1) (Nat.land k 65535) a.2
    rw [Dots.match_eq _ h.1] at he
    exact he.add (ih _ h.2)

theorem entry_ok (d : Dots.Names) (r : Dots.Rule) (p X Y) :
    Comes d.D (Dots.entry d r p X Y) (fun w => full w (Dots.tile X) (Dots.tile Y)) := by
  apply Comes.test
  intro hh
  have hs := r.bound
  simp only [Dots.Template.sized,Bool.and_eq_true] at hs
  simp only [Bool.and_eq_true,Nat.beq_eq] at hh
  filter_upwards [Template.apply r.valid (Dots.picture_inj hh.2),
    collect_ok d p r.n _ (Nat.shiftRight p (Nat.mul 10 r.n)) hs.2] with w hw h'
  rw [← hh.1.1,← hh.1.2,Dots.tile_eq _ hs.1.1,Dots.tile_eq _ hs.1.2,hw]
  exact h'

theorem use_ok (d : Dots.Names) (R X Y a) :
    Comes d.D (Dots.useRule d R X Y a) (fun w => full w (Dots.tile X) (Dots.tile Y)) := entry_ok ..

end XY.Square.Layers
