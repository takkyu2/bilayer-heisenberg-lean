module

public import Bilayer.Reduction.Table
public import XXZ.TraceMove

/-! TraceMove on layer zero. The input and all finite combinatorial tests are shared. -/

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

variable {l r a b : Bands.Spins.Terms} {p : Cell} {u v : ℕ} {D : Dots.Index} {hrep : Dots.Report}

theorem bil_map (w) (p q : Cell) (h : Bands.Spins.moveTest p l a) (h' : Bands.Spins.moveTest q r b) :
    paired w a b = Dots.bil l r (fun i j => full w (Bands.Spins.shapeAt p i) (Bands.Spins.shapeAt q j)) := by
  have h1 := eq_of_beq h
  have h2 := eq_of_beq h'
  have he := congrArg₂ (fun x y => Dots.bil x y (full w)) h1 h2
  simp only [Dots.bil,Dots.total_map] at he
  exact he.symm

theorem contraction_eq (hl : Bands.Spins.Good l) (hr : Bands.Spins.Good r) (p z : Cell)
    (h : Bands.Spins.moveTest z l a) (h' : Bands.Spins.moveTest (z+p) r b) (w) :
    paired w a b = contraction w l r p := by
  rw [bil_map w _ _ h h',contraction,Dots.bil,Dots.bil]
  apply Dots.total_eq
  intro i hi
  apply Dots.total_eq
  intro j hj
  have hf : Dots.Fit (Bands.Spins.shapeAt p j.1) :=
    (hr j hj).push_ok (show Function.Injective (Dots.plus p) from fun _ _ h' => add_left_cancel h')
  have he := (Motion.translate w z).full_move (hl i hi) hf
  rw [Bands.Spins.shapeAt,Dots.push_comp,show Dots.plus z ∘ Dots.plus p = Dots.plus (z+p) by funext x; simp [Dots.plus,add_assoc]] at he
  exact congrArg (fun t => (i.2:ℝ) * j.2 * t) he

def label (n : ℕ) (p : Cell) (w : World) :=
  stagger (rep p) * score w (rep p) (n/2) ((n+1)/2)

theorem measured (hl : ColumnFor n l) (hr : ColumnFor m r) (h₁ : Bands.Spins.Good l) (h₂ : Bands.Spins.Good r)
    (z : Cell) (h : Bands.Spins.moveTest z l a) (h' : Bands.Spins.moveTest (z+((u:ℤ),(v:ℤ))) r b)
    (hc : Comes D hrep (fun w => paired w a b)) (hm : n = (n+m)/2 ∧ m = (n+m+1)/2) (huv : v ≤ u) :
    Comes D (Dots.mulR ((-1:ℤ)^(u+v)) hrep) (label (n+m) (u,v)) := by
  filter_upwards [hc.mul ((-1:ℤ)^(u+v)),moment_eq hl hr ((u:ℤ),(v:ℤ))] with w hw he
  have hp : (((-1:ℤ)^(u+v):ℤ):ℝ) = stagger (u,v) := by
    change _ = (-1:ℝ)^((u:ℤ)+(v:ℤ))
    rw [← Nat.cast_add,zpow_natCast,Int.cast_pow,Int.cast_neg,Int.cast_one]
  rw [hp,contraction_eq h₁ h₂ _ _ h h'] at hw
  have hv : rep ((u:ℤ), (v:ℤ)) = ((u:ℤ),(v:ℤ)) := by
    have hle : (v:ℤ) ≤ (u:ℤ) := by exact_mod_cast huv
    simp only [rep,Int.abs_natCast,max_eq_left hle,min_eq_right hle]
  rw [label,hv,← hm.1,← hm.2,← he]
  exact hw

end Sheet
end XY.Square.Layers
