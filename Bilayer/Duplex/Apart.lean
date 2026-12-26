module

public import Bilayer.Duplex.Equilibrium
public import XXZ.TraceApart

/-! Apart for operators on both layers, adapted from Bilayer.Reduction.Apart. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both
open Finset Matrix
open Bilayer.Pole (Vertex)
open Instrument Pulse.Axis Momentum Bands
namespace Sheet

set_option maxHeartbeats 800000
variable {w : World} {n m : ℕ}

variable {A B : Dots.Tile} {s r : ℕ} {k v : ℕ}

theorem separate_parts (h : ∀ x ∈ A.2, ∀ y ∈ B.2, x ≠ y) (c : Dots.Dye) :
    ∀ᶠ w in large, Commute (part w A c) (part w B c) := by
  have he : ∀ᶠ w in large, ∀ x ∈ A.2, ∀ y ∈ B.2, point w x ≠ point w y :=
    Dots.all_in fun x hx => Dots.all_in fun y hy => apart (h x hx y hy)
  filter_upwards [he] with w hw
  have hr (u : Dots.Stroke Cell) (hu : ∀ a ∈ u, a.1 ∈ A.2) :
      Commute (run w u) (part w B c) := by
    induction u with
    | nil => simp [run]
    | cons a u ih =>
      rw [run]
      exact (out_part a.2 c (hw a.1 (hu a List.mem_cons_self))).mul_left
        (ih fun x hx => hu x (List.mem_cons_of_mem _ hx))
  unfold part art
  apply Commute.smul_left
  generalize Dots.row A.1 A.2.length c = l
  induction l with
  | nil => simp [draw]
  | cons a l ih =>
    rw [draw]
    exact ((hr _ (fun _ h' => (List.of_mem_zip h').1)).smul_left _).add_left ih

theorem vanish_gram (ha : Dots.Fit A) (hb : Dots.Fit B) (hp : Dots.odd A ≠ Dots.odd B)
    (h : ∀ x ∈ A.2, ∀ y ∈ B.2, x ≠ y) (c : Dots.Dye) :
    ∀ᶠ w in large, gram w A B c = 0 := by
  filter_upwards [separate_parts h c,part_adjoint ha c,part_adjoint hb c] with w h1 h2 h3
  apply skew_zero
  rw [conjTranspose_mul,conjTranspose_conjTranspose,h2,h3]
  cases hx : Dots.odd A <;> cases hy : Dots.odd B <;>
    simp [hx,hy,neg_mul,h1.eq] at hp ⊢

end Sheet
end XY.Square.Layers.Both
