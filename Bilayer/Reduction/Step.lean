module

public import Bilayer.Reduction.Keys
public import XXZ.TraceStep

/-! TraceStep on layer zero. The input and all finite combinatorial tests are shared. -/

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

theorem multiply (w p) (x y) :
    unitOp w p (Bands.Spins.appendPair x y) = unitOp w p x * unitOp w p y := by
  simp only [unitOp,Bands.Spins.appendPair,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Dots.place,List.map_append,
    run_append,Nat.add_eq,pow_add]
  rw [mul_comm]

theorem eval_prod (w p) (u v : Dots.Poly) :
    evaluate w p (Bands.Spins.prodPoly u v) = evaluate w p u * evaluate w p v := by
  induction u with
  | nil => simp [evaluate,Bands.Spins.prodPoly]
  | cons a u ih =>
    simp only [evaluate,Bands.Spins.prodPoly,List.flatMap_cons,Dots.total_append,Dots.total_map,multiply,
      Dots.total_cons,Matrix.add_mul,Dots.total_mul] at ih ⊢
    rw [ih]

theorem eval_edge (w p) : evaluate w p Bands.Spins.twoPoly = link w (p 0) (p 1) := by
  rw [Bands.Spins.twoPoly,lines_part]
  have hh := draw_matching w [(p 0,p 1)]
  simp only [part,art,Dots.push,List.map_cons,List.map_nil,List.length_cons,List.length_nil,
    show Dots.twist 2 = 1 by simp [Dots.twist]]
  change (1:ℂ) • draw w (Dots.flat [(p 0,p 1)]) (Dots.fill [(p 0,p 1)].length (Dots.tops 0 .z)) = _
  rw [one_smul,hh]
  simp [chain]

theorem eval_rhs (w : World) (p) (v : Dots.Lin Dots.Label) (c : Dots.Dye) :
    Dots.lin (v.map fun a => (Dots.lines a.1 c,(-2)*a.2)) (evaluate w p) =
    (-2:ℂ) • Dots.lin v (fun a => part w (Dots.push p a) c) := by
  induction v with
  | nil => simp [Dots.lin]
  | cons a v ih =>
    simp only [Dots.lin,List.map_cons,Dots.total_cons,smul_add,smul_smul,Int.cast_mul,Int.cast_neg,
      Int.cast_ofNat,lines_part] at ih ⊢
    rw [ih]

def localStep (w : World) (x y : Cell) (A : Op (Vertex w.L)) :=
  (2:ℂ)⁻¹ • adOp (link w x y) A

variable {p : ℕ → Cell}

theorem apply_step {B : Dots.Label} {v : Dots.Lin Dots.Label} {c : Dots.Dye} (h : Bands.Spins.checkStep B v c)
    (hp : Function.Injective p) :
    ∀ᶠ w in large, localStep w (p 0) (p 1) (part w (Dots.push p B) c) =
      Dots.lin v (fun a => part w (Dots.push p a) c) := by
  filter_upwards [zero_test h hp] with w hw
  unfold Dots.lin at hw
  rw [Dots.total_cons,Dots.total_cons,← Dots.lin,eval_rhs] at hw
  simp only [Int.cast_one,Int.cast_neg,one_smul,neg_one_smul,eval_prod,eval_edge,lines_part] at hw
  rw [← add_assoc,← sub_eq_add_neg,neg_smul,← sub_eq_add_neg,sub_eq_zero] at hw
  rw [localStep,adOp,hw,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

end Sheet
end XY.Square.Layers
