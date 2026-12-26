module

public import Bilayer.Reduction.Normalize
public import XXZ.DotsExpand

/-! Adapt the operator identities in XXZ.DotsExpand to a layer of the bilayer.
All geometry-independent encodings are shared with the single-layer proof. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
open Dots (Dye Stroke Tint Twins wall flipX flipY diag plus Product Label Poly place total mono mono_phase Pattern lines push cross innerPoly star_I_pow total_append total_map total_cons total_mul product)
open Dots.Dye

variable {w : World} {g : ℝ} {f : Cell → Cell}

def unitOp (w : World) (p : ℕ → Cell) (z : Dots.Product) :=
  Complex.I ^ z.1 • run w (Dots.place p z.2)

def evaluate (w : World) (p : ℕ → Cell) (u : Dots.Poly) := Dots.total u (unitOp w p)

theorem line_art (w : World) (p : ℕ → Cell) (u : List ℕ) (s : Dots.Pattern) :
    evaluate w p (s.map (Dots.mono u)) = art w (u.map p) s := by
  induction s with
  | nil => simp [evaluate,art,draw]
  | cons a s ih =>
    change unitOp w p (Dots.mono u a) + evaluate w p (s.map (Dots.mono u)) = _
    rw [ih,unitOp,Dots.mono_phase,art,art,draw,List.length_map,smul_add,smul_smul,List.zip_map_left]
    rfl

theorem lines_part (w p) (A : Dots.Label) (c) :
    evaluate w p (Dots.lines A c) = part w (Dots.push p A) c := by
  simp only [part,Dots.push,List.length_map,Dots.lines,line_art]

theorem cross_eval (w p) (x y) :
    unitOp w p (Dots.cross x y) = (unitOp w p x)ᴴ * unitOp w p y := by
  simp only [unitOp,Dots.cross,conjTranspose_smul,Complex.star_def,Dots.star_I_pow,run_adj,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Dots.place,List.map_append,List.map_reverse,
    run_append,Nat.add_eq,Nat.mul_eq,pow_add]
  rw [mul_comm]

theorem inner_eval (w p) (u v : Dots.Poly) :
    evaluate w p (Dots.innerPoly u v) = (evaluate w p u)ᴴ * evaluate w p v := by
  induction u with
  | nil => simp [evaluate,Dots.innerPoly]
  | cons a u ih =>
    simp only [evaluate,Dots.innerPoly,List.flatMap_cons,Dots.total_append,Dots.total_map,cross_eval,
      Dots.total_cons,conjTranspose_add,Matrix.add_mul,Dots.total_mul] at ih ⊢
    rw [ih]

theorem evaluate_add (w p) (u v : Dots.Poly) :
    evaluate w p (u++v) = evaluate w p u + evaluate w p v := Dots.total_append ..

theorem product_eval (w p A B) :
    (ev w.ψ (evaluate w p (Dots.product A B))).re = full w (Dots.push p A) (Dots.push p B) := by
  simp only [Dots.product,evaluate_add,inner_eval,lines_part,ev_add,Complex.add_re,full,gram]

end XY.Square.Layers
