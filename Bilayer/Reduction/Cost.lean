module

public import Bilayer.Reduction.Allowance
public import Bilayer.Reduction.Report
public import XXZ.DotsEquations

/-! Adapt the operator identities in XXZ.DotsEquations to a layer of the bilayer.
All geometry-independent encodings are shared with the single-layer proof. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
open Dots (Dye Stroke Tint Twins wall flipX flipY diag plus Index Equation Report total Contact fromEdge tile testR mulR focus)
open Dots.Dye

variable {w : World} {g : ℝ} {f : Cell → Cell}

theorem eqn_value {D : Dots.Index} {e : Dots.Equation} {r : Dots.Report}
    (h : Comes D r (fun w => Dots.total (e.terms.map Dots.Contact.edge)
      fun a => full w (Dots.fromEdge a) (Dots.tile e.center))) :
    Comes D (Dots.testR (Dots.focus (Dots.tile e.center) (e.terms.map Dots.Contact.edge))
      (Dots.mulR e.scale r)) (chargeValue e) := by
  apply Comes.test
  intro he
  filter_upwards [h.mul e.scale] with w hw
  rw [chargeValue,ite_eq_left he]
  exact hw

def fee : List Dots.Equation → ℕ
  | [] => 0
  | e::l => Nat.add (allowance e) (fee l)

def charges (v : List Dots.Equation) (w : World) := Dots.total v fun e => chargeValue e w

theorem charges_bound (v) :
    ∀ᶠ w in large, |charges v w| ≤ (fee v:ℝ) * w.g := by
  induction v with
  | nil => exact Eventually.of_forall fun w => by simp [charges,fee]
  | cons e l ih =>
    filter_upwards [charge_bound e,ih] with w hw h'
    change |chargeValue e w + charges l w| ≤ _
    rw [fee,Nat.add_eq,Nat.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add hw h')

end XY.Square.Layers
