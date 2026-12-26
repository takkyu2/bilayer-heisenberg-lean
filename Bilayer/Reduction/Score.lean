module

public import Bilayer.Reduction.Walk
public import XXZ.TraceScore

/-! TraceScore on layer zero. The input and all finite combinatorial tests are shared. -/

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

def wave (w : World) (p : Cell) (c : Dots.Dye) : ℕ → Op (Vertex w.L)
  | 0 => Complex.I • ink w p c
  | n+1 => deriv w (wave w p c n)

def pieceCost (w : World) (p : Cell) (n m : ℕ) (c : Dots.Dye) :=
  (ev w.ψ ((wave w 0 c n)ᴴ * wave w p c m)).re

def score (w : World) (p : Cell) (n m : ℕ) :=
  pieceCost w p n m .x + pieceCost w p n m .y + pieceCost w p n m .z

def ColumnFor (n : ℕ) (u : Bands.Spins.Terms) :=
  ∀ p c, ∀ᶠ w in large, wave w p c n = Dots.lin u (tensor w p c)

theorem initial_ok : ColumnFor 0 Bands.Spins.initial := by
  have he : Dots.tile 67593 = (1,[0]) := by decide +kernel
  intro p c
  apply Eventually.of_forall
  intro w
  have ht : Dots.twist 1 = Complex.I := by simp [Dots.twist]
  simp [wave,Bands.Spins.initial,Dots.lin,tensor,he,Dots.push,Dots.plus,part,art,Dots.row,Dots.fill,Dots.tops,draw,Dots.sgn,run,ht]

variable {l r : Bands.Spins.Terms} {v : List (List Bands.Spins.Hit)}

theorem ColumnFor.next (h : ColumnFor n l) (h' : Bands.Spins.nextOK l v r) : ColumnFor (n+1) r := by
  simp only [Bands.Spins.nextOK,Bool.and_eq_true,beq_iff_eq] at h'
  intro p c
  filter_upwards [h p c,propagation h'.1 p c] with w hw hw'
  rw [wave,hw,hw',← h'.2,clean_eq (w:=w)]

theorem piece_eq (hl : ColumnFor n l) (hr : ColumnFor m r) (p : Cell) (c : Dots.Dye) :
    ∀ᶠ w in large, pieceCost w p n m c =
      Dots.bil l r (fun i j => gram w (Dots.tile i) (Bands.Spins.shapeAt p j) c) := by
  filter_upwards [hl 0 c,hr p c] with w h1 h2
  rw [pieceCost,h1,h2,Dots.lin_adj,Dots.lin_left,Dots.bil]
  apply Dots.total_eq
  intro a _
  rw [Dots.lin_right,← Dots.total_mul]
  apply Dots.total_eq
  intro b _
  have he : Dots.plus 0 = id := funext fun x => zero_add x
  simp only [gram,tensor,he,Dots.push_id,Bands.Spins.shapeAt,mul_assoc]

def contraction (w : World) (l r : Bands.Spins.Terms) (p : Cell) :=
  Dots.bil l r (fun i j => full w (Dots.tile i) (Bands.Spins.shapeAt p j))

theorem moment_eq (hl : ColumnFor n l) (hr : ColumnFor m r) (p : Cell) :
    ∀ᶠ w in large, contraction w l r p = score w p n m := by
  filter_upwards [piece_eq hl hr p .x,piece_eq hl hr p .y,piece_eq hl hr p .z] with w hx hy hz
  rw [score,hx,hy,hz]
  simp only [contraction,full,Dots.bil_add]

end Sheet
end XY.Square.Layers
