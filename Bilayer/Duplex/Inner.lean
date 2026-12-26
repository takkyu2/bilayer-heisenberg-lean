module

public import Bilayer.Duplex.Polynomial
public import Bilayer.Reduction.Products
public import Bilayer.Reduction.Estimate

/-! Power-by-power contraction gives the same physical-layer moment. The charge of either sheet never enters the state choice. -/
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


open Dots (Index)
variable {D : Index} {l r : Terms} {p : Cell} {u v : Column} {a b : Series}

def component (w : World) (A B : Dots.Dye → Op (Vertex w.L)) (c) :=
  (ev w.ψ ((A c)ᴴ * B c)).re

def inner3 (w : World) (A B : Dots.Dye → Op (Vertex w.L)) :=
  component w A B .x + component w A B .y + component w A B .z

def left (w : World) (l : Terms) (c) := line w 0 c l
def right (w : World) (p : Cell) (v : Column) (c) := series w p c v

def stripe (w : World) (p : Cell) (l : Terms) (v : Column) :=
  inner3 w (left w l) (right w p v)

def square (w : World) (p : Cell) (u v : Column) :=
  inner3 w (right w 0 u) (right w p v)

theorem one_component (w : World) (p : Cell) (l r : Terms) (c : Dots.Dye) :
    component w (left w l) (fun c => line w p c r) c =
      Dots.bil l r (fun i j => gram w (Dots.tile i) (shapeAt p j) c) := by
  rw [component,left,line,line,Dots.lin_adj,Dots.lin_left,Dots.bil]
  apply Dots.total_eq
  intro u _
  rw [Dots.lin_right,← Dots.total_mul]
  apply Dots.total_eq
  intro v _
  have he : drift 0 = id := funext no_drift
  simp only [gram,tensor,he,Dots.push_id,shapeAt,mul_assoc]

theorem row_dot (w : World) (p l r) :
    inner3 w (left w l) (fun c => line w p c r) = contraction w l r p := by
  simp only [inner3,one_component,contraction,full,Dots.bil_add]

def Stripe (D : Index) (p : Cell) (l : Terms) (v : Column) (a : Series) :=
  Charges D a (fun w => stripe w p l v)
def Rectangle (D : Index) (p : Cell) (u v : Column) (a : Series) :=
  Charges D a (fun w => square w p u v)

theorem Stripe.empty (D p l) : Stripe D p l [] [] := by
  apply Eventually.of_forall
  intro w
  simp [Spent,stripe,inner3,component,right,series,Dots.empty_ev]

theorem Stripe.cons {q} (hq : Comes D q (fun w => contraction w l r p))
    (h : Stripe D p l v a) : Stripe D p l (r::v) (q::a) := by
  filter_upwards [Charges.head hq h] with w hw
  have he : stripe w p l (r::v) = contraction w l r p + w.g * stripe w p l v := by
    rw [← row_dot]
    simp only [stripe,inner3,component,right,series,Matrix.mul_add,Matrix.mul_smul,ev_add,
      ev_smul,Complex.add_re,Complex.re_ofReal_mul]
    ring
  rwa [he]

theorem Rectangle.empty (D p v) : Rectangle D p [] v [] := by
  apply Eventually.of_forall
  intro w
  simp [Spent,square,inner3,component,right,series,Dots.empty_ev]

theorem Rectangle.cons (ha : Stripe D p l v a) (hb : Rectangle D p u v b) :
    Rectangle D p (l::u) v (plusPoly a (Dots.blank::b)) := by
  filter_upwards [Charges.add ha (Charges.shift hb)] with w hw
  have he : square w p (l::u) v = stripe w p l v + w.g*square w p u v := by
    simp only [stripe,square,inner3,component,left,right,series,conjTranspose_add,
      conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.add_mul,
      Matrix.smul_mul,ev_add,ev_smul,Complex.add_re,Complex.re_ofReal_mul]
    ring
  rwa [he]

end XY.Square.Layers.Both.Sheet
