module

public import Bilayer.Duplex.Edges
public import XXZ.TraceWalk

/-! Transport the checked Pauli stencils to both horizontal and vertical bonds. -/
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

theorem drift_add (p q x) : drift p (drift q x) = drift (p+q) x := by
  obtain ⟨z,l,rfl⟩ := cases_site x
  simp [add_assoc]

@[simp] theorem no_drift (x) : drift 0 x = x := by
  obtain ⟨p,l,rfl⟩ := cases_site x
  simp

theorem drift_inj (p) : Function.Injective (drift p) := by
  intro x y h
  simpa only [drift_add,neg_add_cancel,no_drift] using congrArg (drift (-p)) h

def offset (p : Cell) (e : Dots.Edge) : Dots.Edge := (drift p e.1,e.2)

theorem offset_inj (p) : Function.Injective (offset p) := by
  intro x y h
  exact Prod.ext (drift_inj p (congrArg Prod.fst h)) (show (offset p x).2 = (offset p y).2 from congrArg Prod.snd h)

theorem shifted_plane {s l} (p : Cell) (h : covers s l) :
    covers (s.map (drift p)) (l.map (offset p)) := by
  simp only [covers,List.all_eq_true,Bool.and_eq_true,List.contains_iff_mem] at h ⊢
  intro x hx d hd
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  have hc := h z hz d hd
  refine ⟨List.mem_map.mpr ⟨_,hc.1,rfl⟩,List.mem_map.mpr ⟨_,hc.2,?_⟩⟩
  simp only [offset,retreat,drift_add,add_comm p (-step d)]

theorem shifted_rung {s r} (p : Cell) (h : crosses s r) :
    crosses (s.map (drift p)) (r.map (p+·)) := by
  simp only [crosses,List.all_eq_true,List.contains_iff_mem] at h ⊢
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨_,h z hz,by simp [drift]⟩

def tensor (w : World) (p : Cell) (c : Dots.Dye) (k : ℕ) :=
  part w (Dots.push (drift p) (Dots.tile k)) c

def ready (a : Hit) (k : ℕ) (x y : Cell) :=
  Dots.imageOk a.cells a.src.size 0 && Nat.beq (Dots.tileKey a.cells a.src.input) k &&
    (Dots.pixel (Dots.slot a.cells 0) == x) && (Dots.pixel (Dots.slot a.cells 1) == y)

theorem applied {a : Hit} {k x y} (ha : ready a k x y) (p : Cell) (c : Dots.Dye) :
    ∀ᶠ w in large, localStep w (drift p x) (drift p y) (tensor w p c k) =
      Dots.lin a.action (tensor w p c) := by
  have hs : Bands.Spins.valid a.src := (Bands.Spins.rules a.index).ok
  simp only [ready,Bool.and_eq_true,Nat.beq_eq,beq_iff_eq] at ha
  simp only [Bands.Spins.valid,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true] at hs
  let f := Dots.picture a.cells a.src.size
  have hi := (drift_inj p).comp (Dots.picture_inj ha.1.1.1)
  have h0 : f 0 = x := by
    simpa [f,Dots.picture,show 0 < a.src.size by have := hs.1.1.1; omega] using ha.1.2
  have h1 : f 1 = y := by
    simpa [f,Dots.picture,show 1 < a.src.size by have := hs.1.1.1; omega] using ha.2
  filter_upwards [apply_step (hs.2 c (by cases c <;> simp)) hi] with w hw
  have ho : Dots.lin a.action (tensor w p c) =
      Dots.lin a.src.output (fun A => part w (Dots.push (drift p ∘ f) A) c) := by
    simp only [Bands.Spins.Hit.action,Dots.lin,Dots.total_map]
    apply Dots.total_eq
    intro b hb
    rw [tensor,Dots.tile_eq _ (hs.1.2 _ hb),Dots.push_comp]
  change localStep w ((drift p ∘ f) 0) ((drift p ∘ f) 1) _ = _ at hw
  rw [ho,← hw,Function.comp_apply,Function.comp_apply,h0,h1,← ha.1.1.2,tensor,
    Dots.tile_eq _ hs.1.1.2,Dots.push_comp]

end XY.Square.Layers.Both.Sheet
