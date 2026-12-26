module

public import Bilayer.Duplex.Hits

/-! Exhaust the horizontal and vertical parts separately for each vector term. -/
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

def root (a : Hit) := proj a.e.1
def out (l : List Hit) := l.flatMap Bands.Spins.Hit.action

def horizontal (k : ℕ) (l : List Hit) :=
  (l.all fun a => ready a k a.e.1 (advance a.e.2 a.e.1)) &&
  decide (l.map Bands.Spins.Hit.e).Nodup && covers (Dots.tile k).2 (l.map Bands.Spins.Hit.e)

def upward (k : ℕ) (l : List Hit) :=
  (l.all fun a => ready a k (join (root a) false) (join (root a) true)) &&
  decide (l.map root).Nodup && crosses (Dots.tile k).2 (l.map root)

theorem hits_plane {k l} (h : horizontal k l) (p : Cell) (c : Dots.Dye) :
    ∀ᶠ w in large, (∑ e, across w (tensor w p c k) e) =
      Dots.lin (out l) (tensor w p c) := by
  simp only [horizontal,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  filter_upwards [horizontal_sum (B:=Dots.push (drift p) (Dots.tile k))
    (h.1.2.map (offset_inj p)) (shifted_plane p h.2) c,
    Dots.all_in (fun a ha => applied (h.1.1 a ha) p c)] with w hw h'
  rw [tensor,hw,Dots.total_map,Dots.total_map,out,Dots.lin,Dots.total_flat]
  apply Dots.total_eq
  intro a ha
  simpa only [offset,advance,drift_add,add_comm p,Dots.lin,tensor] using h' a ha

theorem hits_rungs {k l} (h : upward k l) (p : Cell) (c : Dots.Dye) :
    ∀ᶠ w in large, (∑ r, along w (tensor w p c k) r) =
      Dots.lin (out l) (tensor w p c) := by
  simp only [upward,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  filter_upwards [rung_sum (B:=Dots.push (drift p) (Dots.tile k))
    (h.1.2.map (show Function.Injective (p+·) from fun _ _ h => add_left_cancel h))
    (shifted_rung p h.2) c, Dots.all_in (fun a ha => applied (h.1.1 a ha) p c)] with w hw h'
  rw [tensor,hw,Dots.total_map,Dots.total_map,out,Dots.lin,Dots.total_flat]
  apply Dots.total_eq
  intro a ha
  simpa only [drift_join,Dots.lin,tensor] using h' a ha

theorem column_step {k l r} (h : horizontal k l) (hv : upward k r) (p : Cell) (c : Dots.Dye) :
    ∀ᶠ w in large, slope w (tensor w p c k) =
      Dots.lin (out l) (tensor w p c) + (w.g:ℂ) • Dots.lin (out r) (tensor w p c) := by
  have hn : ∀ᶠ w in large, 0 < w.L :=
    (show Tendsto World.L large atTop from tendsto_comap).eventually (eventually_gt_atTop 0)
  filter_upwards [hn,hits_plane h p c,hits_rungs hv p c] with w hn hp hr
  rw [slope_eq hn,hp,hr]

end XY.Square.Layers.Both.Sheet
