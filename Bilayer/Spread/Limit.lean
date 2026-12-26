module

public import Bilayer.Spread.Bilinear

/-! On a large enough torus every finite test agrees with the corresponding integer-lattice test. -/

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Matrix
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Sheet.Spread
open Bilayer (Rung)
open Bilayer.Pole (Vertex Bond operator amount firstSite lastSite)
open Bilayer.Layer (startOf)
open Dots (Dye)
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 900000
variable {w : World} {n m k l : ℕ} {g R : ℝ}
variable {A B : Op (Vertex n)} {S : Finset (Vertex n)}


open Bilayer (wrap ex ey)

def Lifts (F : ∀ n : ℕ, Rung n → ℕ) (f : Cell → ℕ) : Prop :=
  ∀ z, ∀ᶠ n in atTop, F n (wrap n z) = f z

variable {F : ∀ n : ℕ, Rung n → ℕ} {f : Cell → ℕ}

theorem point_lifts (p : Cell) :
    Lifts (fun n => mark (wrap n p)) (mark p) := by
  intro x
  by_cases hx : x = p
  · subst x
    exact Eventually.of_forall fun n => by simp [mark]
  filter_upwards [vertex_separate hx] with n hn
  have h : wrap n x ≠ wrap n p := fun e => hn (by simp only [vertex,e])
  simp only [mark,ite_eq_right h,ite_eq_right hx]

theorem Lifts.step (h : Lifts F f) (m : ℕ) :
    Lifts (fun n => move (ex n) (ey n) m (F n)) (move (1,0) (0,1) m f) := by
  intro x
  filter_upwards [h x,h (x+(1,0)),h (x+(0,1)),h (x-(1,0)),h (x-(0,1))] with
    n he ha hb hc hd
  simp only [map_add,map_sub] at ha hb hc hd
  simp only [move,ex,ey,he,ha,hb,hc,hd]

theorem Lifts.stationary (h : Lifts F f) (m : ℕ) :
    Lifts (fun n => stay m (F n)) (stay m f) := by
  intro x
  filter_upwards [h x] with n hx
  rw [stay,stay,hx]

theorem Lifts.walks (h : Lifts F f) (k : ℕ) :
    Lifts (fun n => run n k (F n)) (walk (1,0) (0,1) k f) := by
  induction k generalizing F f with
  | zero => exact h
  | succ k ih => exact ih (h.step (k+1))

theorem Lifts.changes (h : Lifts F f) (k : ℕ) :
    Lifts (fun n => diff n k (F n)) (marked (1,0) (0,1) k f) := by
  induction k generalizing F f with
  | zero => intro x; exact Eventually.of_forall fun _ => rfl
  | succ k ih =>
    intro x
    filter_upwards [ih (h.step (k+1)) x, (h.stationary (k+1)).walks k x] with n ha hb
    exact congrArg₂ Nat.add ha hb

theorem translate (k l : ℕ) (x y : Cell) :
    ∀ᶠ n in atTop, overlap (ex n) (ey n) k l (wrap n x) (wrap n y) =
      overlap (1,0) (0,1) k l x y := by
  have hr : Lifts (fun n z => run n l (mark z) (wrap n y))
      (fun z => walk (1,0) (0,1) l (mark z) y) :=
    fun z => (point_lifts z).walks l y
  have hd : Lifts (fun n z => diff n l (mark z) (wrap n y))
      (fun z => marked (1,0) (0,1) l (mark z) y) :=
    fun z => (point_lifts z).changes l y
  filter_upwards [hr.changes k x,hd.walks k x] with n ha hb
  exact congrArg₂ Nat.add ha hb

end XY.Square.Layers.Sheet.Spread
