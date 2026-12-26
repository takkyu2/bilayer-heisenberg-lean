module

public import Bilayer.Reduction.Measured
public import XXZ.TraceStamp

/-! TraceStamp on layer zero. The input and all finite combinatorial tests are shared. -/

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

variable {l r a b : Bands.Spins.Terms} {u v : ℕ} {D : Dots.Index}
  {hrep : Dots.Report}

theorem vec0_ok : ColumnFor 0 Bands.Spins.vec0 := initial_ok
theorem vec1_ok : ColumnFor 1 Bands.Spins.vec1 := vec0_ok.next Bands.Spins.check1
theorem vec2_ok : ColumnFor 2 Bands.Spins.vec2 := vec1_ok.next Bands.Spins.check2
theorem vec3_ok : ColumnFor 3 Bands.Spins.vec3 := vec2_ok.next Bands.Spins.check3

theorem stamp (d : Dots.Names) (R : Dots.Library) (f : Dots.Index) (starts : List ℕ)
    (hl : ColumnFor n l) (hr : ColumnFor m r) (h₁ : Bands.Spins.Good l) (h₂ : Bands.Spins.Good r)
    (z : Cell) (h : Bands.Spins.moveTest z l a) (h' : Bands.Spins.moveTest (z+((u:ℤ),(v:ℤ))) r b)
    (he : Dots.confirms (Bands.Spins.outer d R f b a starts) hrep)
    (hm : n = (n+m)/2 ∧ m = (n+m+1)/2 := by decide) (huv : v ≤ u := by decide) :
    Comes d.D (Dots.mulR ((-1:ℤ)^(u+v)) hrep) (label (n+m) (u,v)) :=
  measured hl hr h₁ h₂ z h h' (replace (outer_ok d R f (Bands.Spins.move_ok h₁ h) (Bands.Spins.move_ok h₂ h') starts) he) hm huv

def certified (D : Dots.Index) (n u v : ℕ) (r : Dots.Report) :=
  Comes D r (label n (u,v))

def Covers (D : Dots.Index) (l : List Bands.Spins.Term) :=
  ∀ a ∈ l, certified D a.1 a.2.1 a.2.2.1 a.2.2.2

theorem Covers.cons {l : List Bands.Spins.Term} {hrep : Dots.Report}
    (h : certified D n u v hrep) (hl : Covers D l) :
    Covers D ((n,u,v,hrep)::l) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|he
  · exact h
  exact hl a he

theorem Covers.nil (D) : Covers D [] := by simp [Covers]

theorem Covers.join {l r : List Bands.Spins.Term} (hl : Covers D l) (hr : Covers D r) :
    Covers D (l++r) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hl a) (hr a)

end Sheet
end XY.Square.Layers
