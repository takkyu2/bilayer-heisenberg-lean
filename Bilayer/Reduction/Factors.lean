module

public import Bilayer.Reduction.Images
public import XXZ.DotsFactors

/-! Adapt the operator identities in XXZ.DotsFactors to a layer of the bilayer.
All geometry-independent encodings are shared with the single-layer proof. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
open Dots (Dye Stroke Tint Twins wall flipX flipY diag plus Mode Column scalar scalar_sym Ready total bil total_map total_add total_eq total_nonneg)
open Dots.Dye

variable {w : World} {g : ℝ} {f : Cell → Cell}

def weight (m : Dots.Mode) (w : World) (F : Dots.Column → List ℤ) (a b : Dots.Column) :=
  (Dots.scalar (F a) (F b):ℝ) * form m w a.info b.info

theorem weight_sym {m} {a b} (w F) (ha : Dots.Ready m a) (hb : Dots.Ready m b) :
    weight m w F a b = weight m w F b a := by
  rw [weight,weight,Dots.scalar_sym,(proj_law m).swap w ha.ok hb.ok]

def rectangle (m : Dots.Mode) (w : World) (F : Dots.Column → List ℤ) (l : List Dots.Column) :=
  Dots.total l fun a => Dots.total l fun b => weight m w F a b

variable {m : Dots.Mode} {l : List Dots.Column}

theorem rectangle_split (m w F l) :
    rectangle m w F l =
      Dots.bil (l.map fun a : Dots.Column => (a.info,(F a).headD 0))
        (l.map fun a : Dots.Column => (a.info,(F a).headD 0)) (form m w) +
      rectangle m w (fun a => (F a).tail) l := by
  simp only [rectangle,Dots.bil,Dots.total_map,← Dots.total_add]
  apply Dots.total_eq
  intro a _
  apply Dots.total_eq
  intro b _
  simp only [weight]
  cases F a <;> cases F b <;>
    simp only [List.headD_nil,List.headD_cons,List.tail_nil,List.tail_cons,Dots.scalar,
      show ∀ i j : ℤ, Int.add i j = i+j from fun _ _ => rfl,
      show ∀ i j : ℤ, Int.mul i j = i*j from fun _ _ => rfl,
      Int.cast_zero,Int.cast_add,Int.cast_mul,zero_mul,mul_zero,add_mul,add_zero]

theorem rectangle_pos (hl : ∀ a ∈ l, Dots.Ready m a)
    (F : Dots.Column → List ℤ) (n) (hn : ∀ a ∈ l, (F a).length ≤ n) :
    ∀ᶠ w in large, 0 ≤ rectangle m w F l := by
  induction n generalizing F with
  | zero =>
    apply Eventually.of_forall
    intro w
    exact Dots.total_nonneg fun a ha => Dots.total_nonneg fun b _ => by
      rw [weight,List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hn a ha))]
      cases F b <;> simp [Dots.scalar]
  | succ n ih =>
    have ht : ∀ a ∈ l, (F a).tail.length ≤ n := by
      intro a ha
      simp only [List.length_tail]
      specialize hn _ ha
      omega
    have hp := (proj_law m).pos (l.map fun a => (a.info,(F a).headD 0)) (by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact (hl a ha).ok)
    filter_upwards [hp,ih _ ht] with w hw h'
    rw [rectangle_split]
    exact add_nonneg hw h'

open scoped Classical in
theorem factors_pos (hl : ∀ a ∈ l, Dots.Ready m a) :
    ∀ᶠ w in large, 0 ≤ rectangle m w Dots.Column.weights l := by
  refine rectangle_pos hl _ (l.toFinset.sup fun a => a.weights.length) ?_
  intro a ha
  exact Finset.le_sup (f:=fun a => a.weights.length) (List.mem_toFinset.mpr ha)

end XY.Square.Layers
