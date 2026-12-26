module

public import Bilayer.Stamp.Dot
public import Bilayer.Stamp.Abel

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Weighted.Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows}

/-! # The prefix through degree m and its successive differences -/

def atMost (α : Cell → R) (z t : ℝ) (V : Plan) (m : ℕ) :=
  readAt α z t V - readAt α z t (later m V)

def fromDeg (α : Cell → R) (z t : ℝ) (V : Plan) (j : ℕ) :=
  readAt α z t (V.filter fun a => Nat.ble j a.deg)

theorem read_from (α : Cell → R) (z t : ℝ) (V : Plan) (j : ℕ) :
    fromDeg α z t V j - fromDeg α z t V (j+1) =
      (t:ℂ)^j • amountAt α z (layerRows j V) := by
  induction V with
  | nil => simp [fromDeg,layerRows,amountAt,readAt_empty]
  | cons a V ih =>
    rw [layerRows,List.flatMap_cons,← layerRows,amountAt_append,smul_add,← ih]
    unfold fromDeg
    simp only [List.filter_cons,Nat.ble_eq,Nat.beq_eq]
    rcases lt_trichotomy a.deg j with h|h|h
    · simp [h.not_ge,h.ne,show ¬j+1 ≤ a.deg by omega,amountAt]
    · simp only [h,le_refl,↓reduceIte,show ¬ j+1 ≤ j by omega,readAt_cons,dot]
      abel
    · simp only [h.le,show j+1 ≤ a.deg by omega,↓reduceIte,Ne.symm h.ne,readAt_cons]
      simp [amountAt]

theorem atMost_zero (α : Cell → R) (z t : ℝ) (V : Plan) :
    atMost α z t V 0 = amountAt α z (layerRows 0 V) := by
  have hx := read_from α z t V 0
  have h : V.filter (fun a => Nat.ble 0 a.deg) = V :=
    List.filter_eq_self.mpr (fun _ _ => Nat.ble_eq.mpr (Nat.zero_le _))
  simpa [fromDeg,atMost,later,h] using hx

theorem atMost_step (α : Cell → R) (z t : ℝ) (V : Plan) (j : ℕ) :
    atMost α z t V (j+1) - atMost α z t V j =
      (t:ℂ)^(j+1) • amountAt α z (layerRows (j+1) V) := by
  rw [← read_from]
  unfold atMost later fromDeg
  abel

theorem clipped_step (α : Cell → R) (z y r : ℝ) (V : Plan) (D : Finset R) (j : ℕ) :
    prune D (atMost α z (r*y) V (j+1)) - prune D (atMost α z (r*y) V j) =
      (r:ℂ)^(j+1) • (prune D (atMost α z y V (j+1)) - prune D (atMost α z y V j)) := by
  rw [← map_sub,← map_sub,atMost_step,atMost_step,map_smul,map_smul,smul_smul,
    Complex.ofReal_mul,mul_pow]
end Bilayer.Triplet.Cluster.Stamp
