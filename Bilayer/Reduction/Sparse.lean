module

public import Bilayer.Reduction.Pairs
public import XXZ.DotsSparse

/-! Adapt the operator identities in XXZ.DotsSparse to a layer of the bilayer.
All geometry-independent encodings are shared with the single-layer proof. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
open Dots (Dye Stroke Tint Twins wall flipX flipY diag plus val pushTerm extend residual pairsPoly product carry push combine_val total_cons)
open Dots.Dye

variable {w : World} {g : ℝ} {f : Cell → Cell}

variable {p : ℕ → Cell}

theorem push_val (hp : Function.Injective p) (z) (k : ℤ) (l) :
    ∀ᶠ w in large, Dots.val (read p w) (Dots.pushTerm z k l) =
      (k:ℝ) * (ev w.ψ (unitOp w p z)).re + Dots.val (read p w) l := by
  filter_upwards [normal_real hp z.1 z.2] with w hw
  rw [unitOp,hw]
  simp only [Dots.pushTerm,Nat.add_eq,cond_eq_ite,beq_iff_eq]
  split
  · rename_i h; rw [h]; simp
  · rw [Dots.combine_val,Int.cast_mul,mul_assoc]

theorem extend_val (hp : Function.Injective p) (k : ℤ) (v l) :
    ∀ᶠ w in large, Dots.val (read p w) (Dots.extend k v l) =
      (k:ℝ) * (ev w.ψ (evaluate w p v)).re + Dots.val (read p w) l := by
  induction v with
  | nil => simp [Dots.extend,evaluate]
  | cons z v ih =>
    filter_upwards [ih,push_val hp z k (Dots.extend k v l)] with w hw h'
    rw [Dots.extend,h',hw,evaluate,evaluate,Dots.total_cons,ev_add,Complex.add_re,mul_add,add_assoc]

theorem residual_val (hp : Function.Injective p) (l) :
    ∀ᶠ w in large, Dots.val (read p w) (Dots.residual l) = -Dots.val (fun u => moment w (Dots.carry p u)) l := by
  induction l with
  | nil => simp [Dots.residual,Dots.val]
  | cons a l ih =>
    filter_upwards [ih,extend_val hp (-a.2) (Dots.pairsPoly a.1) (Dots.residual l)] with w hw h'
    rw [Dots.residual,h',hw,pairs_eval,Int.cast_neg,neg_mul,← neg_add]
    rfl

theorem Template.apply {T : Dots.Template} (h : T.check) (hp : Function.Injective p) :
    ∀ᶠ w in large, full w (Dots.push p T.left) (Dots.push p T.right) =
      Dots.val (fun u => moment w (Dots.carry p u)) T.rhs := by
  filter_upwards [extend_val hp 1 (Dots.product T.left T.right) (Dots.residual T.rhs),
    residual_val hp T.rhs] with w hw h'
  have he : Dots.val (read p w) (Dots.extend 1 (Dots.product T.left T.right) (Dots.residual T.rhs)) = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    rw [eq_of_beq (List.all_eq_true.mp h _ ha),Int.cast_zero,zero_mul]
  rw [hw,h',product_eval,Int.cast_one,one_mul,← sub_eq_add_neg,sub_eq_zero] at he
  exact he

end XY.Square.Layers
