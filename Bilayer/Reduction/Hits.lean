module

public import Bilayer.Reduction.Deriv
public import XXZ.TraceFire

/-! TraceFire on layer zero. The input and all finite combinatorial tests are shared. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Instrument Pulse.Axis Momentum Bands
namespace Sheet

set_option maxHeartbeats 800000
variable {w : World} {n m : ℕ}

def tensor (w : World) (p : Cell) (c : Dots.Dye) (k : ℕ) :=
  part w (Dots.push (Dots.plus p) (Dots.tile k)) c

theorem applied {a : Bands.Spins.Hit} {k} (ha : a.ready k) (p : Cell) (c : Dots.Dye) :
    ∀ᶠ w in large, localStep w (p+a.e.1) (p+a.e.1+step a.e.2) (tensor w p c k) =
      Dots.lin a.action (tensor w p c) := by
  have hs : Bands.Spins.valid a.src := (Bands.Spins.rules a.index).ok
  simp only [Bands.Spins.Hit.ready,Bool.and_eq_true,Nat.beq_eq,beq_iff_eq] at ha
  simp only [Bands.Spins.valid,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true] at hs
  let f := Dots.picture a.cells a.src.size
  have hi : Function.Injective (Dots.plus p ∘ f) :=
    (show Function.Injective (Dots.plus p) from fun i j h => add_left_cancel h).comp (Dots.picture_inj ha.1.1)
  have h0 : f 0 = a.e.1 := by simp [f,Dots.picture,Bands.Spins.Hit.e,show 0 < a.src.size by have := hs.1.1.1; omega]
  have h1 : f 1 = a.e.1+step a.e.2 := by
    simpa [f,Dots.picture,show 1 < a.src.size by have := hs.1.1.1; omega] using ha.2
  filter_upwards [apply_step (hs.2 c (by cases c <;> simp)) hi] with w hw
  have ho : Dots.lin a.action (tensor w p c) =
      Dots.lin a.src.output (fun A => part w (Dots.push (Dots.plus p ∘ f) A) c) := by
    simp only [Bands.Spins.Hit.action,Dots.lin,Dots.total_map]
    apply Dots.total_eq
    intro b hb
    rw [tensor,Dots.tile_eq _ (hs.1.2 _ hb),Dots.push_comp]
  rw [ho,← hw,Function.comp_apply,Function.comp_apply,h0,h1,← ha.1.2,tensor,Dots.tile_eq _ hs.1.1.2,
    Dots.push_comp,Dots.plus,Dots.plus,add_assoc]

theorem hits {k : ℕ} {l : List Bands.Spins.Hit} (h : Bands.Spins.planned k l) (p : Cell) (c : Dots.Dye) :
    ∀ᶠ w in large, deriv w (tensor w p c k) = Dots.lin (l.flatMap Bands.Spins.Hit.action) (tensor w p c) := by
  simp only [Bands.Spins.planned,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  filter_upwards [exhaust (B:=Dots.push (Dots.plus p) (Dots.tile k)) (h.1.2.map (Bands.Spins.offset_inj p))
    (Bands.Spins.shift_cover p h.2) c,Dots.all_in (fun a ha => applied (h.1.1 a ha) p c)] with w hw h'
  rw [tensor,hw,Dots.total_map,Dots.total_map,Dots.lin,Dots.total_flat]
  exact Dots.total_eq fun a ha => h' a ha

end Sheet
end XY.Square.Layers
