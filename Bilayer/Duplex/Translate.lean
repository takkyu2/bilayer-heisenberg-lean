module

public import Bilayer.Duplex.Ledger

/-! Translate one half of the product before evaluating the packed rows. -/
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


def shapeAt (p : Cell) (k : ℕ) := Dots.push (drift p) (Dots.tile k)
def moveTest (p : Cell) (l a : Terms) :=
  (l.map fun i => (shapeAt p i.1,i.2)) == (a.map fun i => (Dots.tile i.1,i.2))
def contraction (w : World) (l r : Terms) (p : Cell) :=
  Dots.bil l r (fun i j => full w (Dots.tile i) (shapeAt p j))

variable {l r a b : Bands.Spins.Terms} {p : Cell} {u v : ℕ} {D : Dots.Index} {hrep : Dots.Report}

theorem bil_map (w) (p q : Cell) (h : moveTest p l a) (h' : moveTest q r b) :
    paired w a b = Dots.bil l r (fun i j => full w (shapeAt p i) (shapeAt q j)) := by
  have h1 := eq_of_beq h
  have h2 := eq_of_beq h'
  have he := congrArg₂ (fun x y => Dots.bil x y (full w)) h1 h2
  simp only [Dots.bil,Dots.total_map] at he
  exact he.symm

theorem contraction_eq (hl : Bands.Spins.Good l) (hr : Bands.Spins.Good r) (p z : Cell)
    (h : moveTest z l a) (h' : moveTest (z+p) r b) (w) :
    paired w a b = contraction w l r p := by
  rw [bil_map w _ _ h h',contraction,Dots.bil,Dots.bil]
  apply Dots.total_eq
  intro i hi
  apply Dots.total_eq
  intro j hj
  have hf : Dots.Fit (shapeAt p j.1) :=
    (hr j hj).push_ok (drift_inj p)
  have he := (Motion.translate w z).full_move (hl i hi) hf
  rw [shapeAt,Dots.push_comp,show drift z ∘ drift p = drift (z+p) from funext (drift_add z p)] at he
  exact congrArg (fun t => (i.2:ℝ) * j.2 * t) he


def matchesAt (p z : Cell) (l r a b : Terms) :=
  good l && good r && moveTest z l a && moveTest (z+p) r b

theorem contract_ok {z} (hc : matchesAt p z l r a b) (ha : Rect D a b hrep) :
    Comes D hrep (fun w => contraction w l r p) := by
  simp only [matchesAt,Bool.and_eq_true] at hc
  filter_upwards [ha] with w hw
  rw [← contraction_eq (good_ok hc.1.1.1) (good_ok hc.1.1.2) p z hc.1.2 hc.2]
  exact hw

end XY.Square.Layers.Both.Sheet
