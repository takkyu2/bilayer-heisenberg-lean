module

public import Bilayer.Reduction.Permute

/-! Remove the expectations over origin and orientation for a two-layer ground state. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open scoped BigOperators
open Bilayer.Dynamic (turnCell Frame view)
open Bands (SquareSym rep)

set_option maxHeartbeats 800000
variable {w : World} {n : ℕ}

theorem phase_sym : SquareSym stagger :=
  ⟨fun i j => Dots.flipY_sign (i,j),fun i j => Dots.diag_sign (i,j)⟩

theorem phase_eq (z : Cell) : Bilayer.Layer.phase z = stagger z := by
  rw [← Bilayer.Layer.phase_pow,← phase_sym.reduce z.1 z.2]
  change _ = (-1:ℝ)^(|z.1|+|z.2|)
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs,← Nat.cast_add,zpow_natCast]

theorem same_bit (w : World) (z : Cell) :
    Bilayer.shade (Bilayer.wrap w.L (rep z)) = Bilayer.Layer.flag z := by
  have h := (paint w (rep z)).trans ((phase_sym.at_rep z).trans (phase_eq z).symm)
  change Bilayer.sublatticeSign (Bilayer.shade (Bilayer.wrap w.L (rep z))) =
    Bilayer.sublatticeSign (Bilayer.Layer.flag z) at h
  generalize Bilayer.shade (Bilayer.wrap w.L (rep z)) = a at *
  generalize Bilayer.Layer.flag z = b at *
  cases a <;> cases b <;> norm_num [Bilayer.sublatticeSign] at *

theorem turn_shape {F : Cell → ℝ} (h : SquareSym F) (f : Frame) (z : Cell) :
    F (turnCell f z) = F z := by
  rcases f with ⟨a,b,c⟩
  rcases z with ⟨i,j⟩
  cases a <;> cases b <;> cases c <;> simp [turnCell,h.flip,h.flip']
  all_goals exact h.swap _ _

theorem moved_entry (w : World) (k : ℕ) (z : Cell) (p : Bilayer.Dynamic.Pose w.L) :
    Bilayer.Dynamic.data w.u (view p (Bilayer.Layer.site z)) p.2 k =
      Bilayer.Dynamic.data w.u (point w (rep z)) (point w 0) k := by
  have h := translation_data w p.2
    (Bilayer.wrap w.L (turnCell p.1 z),Bilayer.Layer.flag z) k
  refine h.trans ?_
  have hh : point w 0 = center w.L := by
    simp [point,vertex,map_zero,center,Bilayer.shade]
  rw [hh]
  have he : point w (rep z) = (Bilayer.wrap w.L (rep z),Bilayer.Layer.flag z) :=
    Prod.ext rfl (same_bit w z)
  rw [he]
  exact (turn_shape (shape w k (Bilayer.Layer.flag z)) p.1 z).trans
    ((shape w k (Bilayer.Layer.flag z)).at_rep z).symm

theorem input_eq (w : World) (k : ℕ) (z : Cell) :
    Bilayer.Layer.input w.u k z =
      stagger (rep z) * Bilayer.Dynamic.data w.u (point w 0) (point w (rep z)) k := by
  rw [Bilayer.Layer.input,phase_eq,phase_sym.at_rep]
  congr 1
  rw [Bilayer.Dynamic.around]
  simp_rw [moved_entry]
  rw [Finset.expect_const (by simp)]
  exact Bilayer.Pole.data_swap w.u _ _ k

end XY.Square.Layers
