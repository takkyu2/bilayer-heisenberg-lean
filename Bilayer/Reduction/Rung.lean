module

public import Bilayer.Reduction.Incident

/-! The shifted Pauli inner product has norm two. Subtracting the scalar is free for a skew probe. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Dots (Dye)
open Dots.Dye

set_option maxHeartbeats 800000
variable {w : World} {n : ℕ}
variable {i j : Vertex n}

def duo (i j : Vertex n) (a : Dye) := spin i a * spin j a

theorem duo_sq (h : i ≠ j) (a) : duo i j a * duo i j a = 1 := by
  rw [duo, Matrix.mul_assoc, ← Matrix.mul_assoc (spin j a),(separate h.symm a a).eq,
    Matrix.mul_assoc (spin i a),sq,Matrix.mul_one,sq]

theorem duo_mul (h : i ≠ j) {a b} (ha : a ≠ b) :
    duo i j a * duo i j b = -duo i j (Dots.third a b) := by
  rw [duo,duo, Matrix.mul_assoc, ← Matrix.mul_assoc (spin j a),(separate h.symm a b).eq,
    Matrix.mul_assoc (spin i b),← Matrix.mul_assoc,times _ _ _ ha,times _ _ _ ha,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  split <;> simp only [neg_mul,mul_neg,neg_neg,Complex.I_mul_I,neg_one_smul,duo]

theorem pair_sq (h : i ≠ j) :
    (pair i j + 1) * (pair i j + 1) = 1 + 1 + 1 + 1 := by
  change (duo i j x + duo i j y + duo i j z + 1) * (duo i j x + duo i j y + duo i j z + 1) = _
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.one_mul,Matrix.mul_one,duo_sq h,
    duo_mul h (show x ≠ y by decide),duo_mul h (show x ≠ z by decide),
    duo_mul h (show y ≠ x by decide),duo_mul h (show y ≠ z by decide),
    duo_mul h (show z ≠ x by decide),duo_mul h (show z ≠ y by decide),Dots.third]
  abel

theorem shift_norm (w : World) {i j : Vertex w.L} (h : i ≠ j) (u : Dots.Stroke Cell) :
    ‖ev w.ψ ((pair i j + 1) * run w u)‖ ≤ 2 := by
  have hu := ev_square w.ψ ((pair i j + 1) * run w u)
  rw [conjTranspose_mul,conjTranspose_add,conjTranspose_one,pair_adj h,
    Matrix.mul_assoc,← Matrix.mul_assoc (pair i j + 1),pair_sq h] at hu
  simp only [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,run_unit,ev_add,
    ev_one,w.normal] at hu
  have hc : XY.mass (((pair i j + 1) * run w u) *ᵥ w.ψ) = 4 := by
    apply Complex.ofReal_injective
    rw [Matrix.add_mul,Matrix.one_mul,← hu]
    norm_num
  have hb := ev_bound w.ψ (((1:ℂ)/2) • ((pair i j + 1) * run w u))
  rw [ev_smul,norm_mul,Matrix.smul_mulVec,XY.mass_smul,hc,w.normal] at hb
  norm_num at hb
  linarith only [hb]

theorem shift_draw (w : World) {i j : Vertex w.L} (h : i ≠ j) (u : List Cell)
    (s : Dots.Pattern) :
    ‖ev w.ψ ((pair i j + 1) * draw w u s)‖ ≤ 2 * (s.length:ℝ) := by
  induction s with
  | nil => simp [draw]
  | cons a l ih =>
    rw [draw,Matrix.mul_add,ev_add,List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,
      add_comm _ (2:ℝ)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [Matrix.mul_smul,ev_smul,norm_mul,
      show ‖Dots.sgn a.1‖ = 1 by cases a.1 <;> simp [Dots.sgn],one_mul]
    exact shift_norm w h _

def width (B : Dots.Tile) := (Dots.row B.1 B.2.length .z).length

theorem field_bound {B : Dots.Tile} (ha : (part w B .z)ᴴ = -part w B .z)
    {i j : Vertex w.L} (h : i ≠ j) : |field w B i j| ≤ 2 * (width B:ℝ) := by
  have he : field w B i j = (ev w.ψ ((pair i j + 1) * part w B .z)).re := by
    rw [field,Matrix.add_mul,Matrix.one_mul,ev_add,Complex.add_re,skew_zero ha,add_zero]
  rw [he]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [part,art,Matrix.mul_smul,ev_smul,norm_mul,
    show ‖Dots.twist B.2.length‖ = 1 by unfold Dots.twist; split <;> simp,one_mul]
  exact shift_draw w h _ _

end XY.Square.Layers
