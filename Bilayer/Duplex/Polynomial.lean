module

public import Bilayer.Duplex.Translate

/-! Bookkeeping for evaluation in the actual coupling of the ground state. -/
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
abbrev Series := List Report

def plusPoly : Series → Series → Series
  | [], v => v
  | u, [] => u
  | a::u,b::v => Dots.sumR a b :: plusPoly u v

def mulPoly (x : ℤ) (a : Series) := a.map (Dots.mulR x)

/-- All coefficients refer to the same w. Only the formal argument of the
Horner expression is expanded. -/
def Spent (D : Index) (w : World) : Series → ℝ → Prop
  | [], x => x = 0
  | a::l,x => ∃ v y, Means (value D w) a v ∧ Spent D w l y ∧ x = v + w.g*y

def Charges (D : Index) (a : Series) (f : World → ℝ) :=
  ∀ᶠ w in large, Spent D w a (f w)

variable {D : Index} {a b : Series} {x y : ℝ} {f g : World → ℝ}

theorem Spent.add (h : Spent D w a x) (k : Spent D w b y) :
    Spent D w (plusPoly a b) (x+y) := by
  induction a generalizing b x y with
  | nil =>
    rw [Spent] at h
    rwa [plusPoly,h,zero_add]
  | cons u a ih =>
    cases b with
    | nil =>
      rw [Spent] at k
      change Spent D w (u::a) (x+y)
      rwa [k,add_zero]
    | cons v b =>
      rw [Spent] at h k
      obtain ⟨p,r,hp,hr,rfl⟩ := h
      obtain ⟨q,s,hq,hs,rfl⟩ := k
      rw [plusPoly,Spent]
      exact ⟨_,_,hp.add hq,ih hr hs,by ring⟩

theorem Spent.mul (h : Spent D w a x) (t : ℤ) :
    Spent D w (mulPoly t a) ((t:ℝ)*x) := by
  induction a generalizing x with
  | nil =>
    rw [Spent] at h
    simp [mulPoly,Spent,h]
  | cons u a ih =>
    rw [Spent] at h
    obtain ⟨p,r,hp,hr,rfl⟩ := h
    change Spent D w (Dots.mulR t u :: mulPoly t a) _
    rw [Spent]
    exact ⟨_,_,hp.mul t,ih hr,by ring⟩

theorem Charges.zero (D) : Charges D [] (fun _ => 0) :=
  Eventually.of_forall fun _ => by rw [Spent]

theorem Charges.add (h : Charges D a f) (k : Charges D b g) :
    Charges D (plusPoly a b) (fun w => f w + g w) := by
  filter_upwards [h,k] with w hx hy using hx.add hy

theorem Charges.times (h : Charges D a f) (t : ℤ) :
    Charges D (mulPoly t a) (fun w => (t:ℝ) * f w) :=
  h.mono fun _ hw => hw.mul t

theorem Charges.shift (h : Charges D a f) : Charges D (Dots.blank :: a) (fun w => w.g * f w) := by
  filter_upwards [h] with w hw
  rw [Spent]
  exact ⟨_,_,Dots.means_blank,hw,(zero_add _).symm⟩

theorem Charges.head {r : Report} (hr : Comes D r f) (h : Charges D a g) :
    Charges D (r::a) (fun w => f w + w.g*g w) := by
  filter_upwards [hr,h] with w hw hv
  rw [Spent]
  exact ⟨_,_,hw,hv,rfl⟩

end XY.Square.Layers.Both.Sheet
