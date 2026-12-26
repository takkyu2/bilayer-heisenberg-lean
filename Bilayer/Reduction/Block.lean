module

public import Bilayer.Reduction.Factors
public import XXZ.DotsBlock

/-! Adapt the operator identities in XXZ.DotsBlock to a layer of the bilayer.
All geometry-independent encodings are shared with the single-layer proof. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
open Dots (Dye Stroke Tint Twins wall flipX flipY diag plus Names Ready inspect Column stripe total means_blank total_cons total_add total_eq Data matrix Report Means Index block ready sumR mulR Mode)
open Dots.Dye

variable {w : World} {g : ℝ} {f : Cell → Cell}

variable {m : Dots.Mode} {a b : Dots.Column} {l : List Dots.Column}

theorem inspect_ok (d : Dots.Names) (R H i) (ha : Dots.Ready m a) (hb : Dots.Ready m b) :
    Comes d.D (Dots.inspect d R m H a b i) (fun w => weight m w Dots.Column.weights a b) :=
  (projected d R H i ha hb).mul _

theorem stripe_ok (d : Dots.Names) (R H i) (ha : Dots.Ready m a) (hl : ∀ b ∈ l, Dots.Ready m b) :
    Comes d.D (Dots.stripe d R m H a l i) (fun w => Dots.total l (weight m w Dots.Column.weights a)) := by
  induction l generalizing i with
  | nil => exact Eventually.of_forall fun _ => Dots.means_blank
  | cons b l ih =>
    exact (inspect_ok d R H i ha (hl b List.mem_cons_self)).add
      (ih (Nat.add i m.width) fun c hc => hl c (List.mem_cons_of_mem _ hc))

theorem rectangle_cons (w) (ha : Dots.Ready m a) (hl : ∀ b ∈ l, Dots.Ready m b) :
    rectangle m w Dots.Column.weights (a::l) =
      weight m w Dots.Column.weights a a + ((2:ℤ):ℝ) * Dots.total l (weight m w Dots.Column.weights a)
        + rectangle m w Dots.Column.weights l := by
  simp only [rectangle,Dots.total_cons,Dots.total_add]
  rw [show Dots.total l (fun b => weight m w Dots.Column.weights b a) =
    Dots.total l (weight m w Dots.Column.weights a) from Dots.total_eq fun b hb => weight_sym _ _ (hl b hb) ha]
  push_cast
  ring

theorem matrix_ok (d : Dots.Names) (R) {u : Dots.Data} (h : ∀ a ∈ u.map Prod.fst, Dots.Ready m a) :
    Comes d.D (Dots.matrix d R m u) (fun w => rectangle m w Dots.Column.weights (u.map Prod.fst)) := by
  induction u with
  | nil => exact Eventually.of_forall fun _ => Dots.means_blank
  | cons a u ih =>
    simp only [List.map_cons,List.forall_mem_cons] at h
    have hh := ((inspect_ok d R a.2 0 h.1 h.1).add
      ((stripe_ok d R a.2 m.width h.1 h.2).mul 2)).add (ih h.2)
    filter_upwards [hh] with w hw
    rw [List.map_cons,rectangle_cons w h.1 h.2]
    exact hw

def Positive (D : Dots.Index) (a : Dots.Report) : Prop :=
  a.ok = true → ∀ᶠ w in large, ∃ z : ℝ, Dots.Means (value D w) a z ∧ 0 ≤ z

theorem block_ok (d : Dots.Names) (R m l) : Positive d.D (Dots.block d R m l) := by
  intro h
  have ha := (Bool.and_eq_true_iff.mp h).1
  have hl : ∀ a ∈ l.map Prod.fst, Dots.Ready m a := by
    intro a hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    exact Dots.ready (List.all_eq_true.mp ha b hb)
  filter_upwards [matrix_ok d R hl,factors_pos hl] with w hw h'
  exact ⟨_,Dots.Means.test fun _ => hw,h'⟩

theorem Positive.add {D : Dots.Index} {a b : Dots.Report} (ha : Positive D a) (hb : Positive D b) :
    Positive D (Dots.sumR a b) := by
  intro h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  filter_upwards [ha h₁,hb h₂] with w hw h'
  obtain ⟨u,hu,h₁⟩ := hw
  obtain ⟨v,hv,h₂⟩ := h'
  exact ⟨_,hu.add hv,add_nonneg h₁ h₂⟩

theorem Positive.multiple {D : Dots.Index} {a : Dots.Report} (ha : Positive D a) (n : ℕ) :
    Positive D (Dots.mulR n a) := by
  intro h
  filter_upwards [ha h] with w hw
  obtain ⟨u,hu,h₁⟩ := hw
  exact ⟨_,hu.mul n,mul_nonneg (by positivity) h₁⟩

end XY.Square.Layers
