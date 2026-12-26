module

public import Bilayer.Duplex.Table

/-! Subdivide a rectangular contraction before substituting its integer total. -/
@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both.Sheet
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
set_option maxHeartbeats 900000

open Instrument Pulse.Axis Momentum Bands
open Bands.Spins (Terms Hit)
variable {w : World}

open Dots (Index Report Means)
open Dots.Atlas (Script)
variable {D : Index} {l r a b : Terms} {X Y : Report}

/-- Sparse labels can have any order at this stage. The local integer identity
uses the positions 0..len-1. A sum at the global indices follows algebraically. -/
structure LedgerRow where
  label : Index
  weight : ℕ → ℤ
  len : ℕ

def rowTotal (v : Index) (d : LedgerRow) : ℕ → Report
  | 0 => Dots.blank
  | n+1 => Dots.sumR (Dots.monomial (v n) (d.weight n)) (rowTotal v d n)

def rowValue (D : Index) (w : World) (d : LedgerRow) : ℕ → ℝ
  | 0 => 0
  | n+1 => (d.weight n:ℝ) * value D w n + rowValue D w d n

theorem sums (D v w d n) : Means (value D w) (rowTotal v d n)
    (rowValue (D ∘ v) w d n) := by
  induction n with
  | zero => exact Dots.means_blank
  | succ n ih => exact (Dots.means_mono _ _).add ih

def LedgerRow.post (d : LedgerRow) := rowTotal d.label d d.len

def settled (X : Report) (d : LedgerRow) :=
  Dots.closed (Dots.sumR X (Dots.mulR (-1) (rowTotal id d d.len)))

theorem settle {d : LedgerRow} {f : World → ℝ}
    (ha : Comes (D ∘ d.label) X f) (he : settled X d) : Comes D d.post f := by
  filter_upwards [ha] with w hw
  have hh := (hw.add ((sums (D ∘ d.label) id w d d.len).mul (-1))).done he
  have hz : f w = rowValue (D ∘ d.label) w d d.len := by
    change f w + ((-1:ℤ):ℝ) * rowValue (D ∘ d.label) w d d.len = 0 at hh
    push_cast at hh; linarith
  rw [hz]
  exact sums D d.label w d d.len

def good (l : Terms) := l.all fun a => Dots.validTile (Dots.tile a.1)

theorem good_ok (h : good l) : Bands.Spins.Good l :=
  fun a ha => Dots.valid_tile (List.all_eq_true.mp h a ha)

def Rect (D : Index) (l r : Terms) (X : Report) :=
  Comes D X (fun w => paired w l r)

def exactCheck (D : Index) (R : Atlas.Book) (s : Script) (l r : Terms) (v : List ℕ)
    (d : LedgerRow) :=
  good l && good r && settled (areaCost (D ∘ d.label) R s r l v) d

theorem exact_done {R s v d} (h : exactCheck D R s l r v d) :
    Rect D l r d.post := by
  simp only [exactCheck,Bool.and_eq_true] at h
  exact settle (outer_ok (D ∘ d.label) R s (good_ok h.1.1) (good_ok h.1.2) v) h.2

theorem Rect.stack (k : ℕ) (hx : Rect D (l.take k) r X) (hy : Rect D (l.drop k) r Y) :
    Rect D l r (Dots.sumR X Y) := by
  filter_upwards [Comes.add hx hy] with w hw
  have he : paired w (l.take k) r + paired w (l.drop k) r = paired w l r := by
    unfold paired Dots.bil
    rw [← Dots.total_append,List.take_append_drop]
  rwa [he] at hw

theorem Rect.compress {d : LedgerRow} (hx : Rect D l r X)
    (he : Dots.closed (Dots.sumR X (Dots.mulR (-1) d.post))) : Rect D l r d.post := by
  filter_upwards [hx] with w hw
  have hh := (hw.add ((sums D d.label w d d.len).mul (-1))).done he
  have hz : paired w l r = rowValue (D ∘ d.label) w d d.len := by
    push_cast at hh; linarith
  rw [hz]
  exact sums D d.label w d d.len

end XY.Square.Layers.Both.Sheet
