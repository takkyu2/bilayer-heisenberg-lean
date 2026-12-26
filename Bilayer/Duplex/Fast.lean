module

public import Bilayer.Duplex.Sparse
public import XXZ.AtlasFast

/-! Fast for operators on both layers, adapted from Bilayer.Reduction.Fast. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both.Atlas
open Finset SquareBand.Gram

variable {m : Dots.Mode} {g : Format} {n d i j k : ℕ} {w : World} {D : Dots.Index}

def decoded (p : ℕ → Cell) (w : World) (i : ℕ) := read p w (Function.invFun Dots.Atlas.encode i)

variable {p : ℕ → Cell}

theorem one_val (hp : Function.Injective p) (z) (k : ℤ) :
    ∀ᶠ w in large, Dots.val (decoded p w) (Dots.Atlas.encoded z k) =
      (k:ℝ) * (ev w.ψ (unitOp w p z)).re := by
  filter_upwards [normal_real hp z.1 z.2] with w hw
  rw [unitOp,hw]
  simp only [Dots.Atlas.encoded,Nat.add_eq,cond_eq_ite,beq_iff_eq]
  split
  · rename_i h; simp [h,Dots.val]
  · simp only [Dots.val,Dots.total_cons,Dots.total_nil,add_zero,decoded,Int.cast_mul,mul_assoc,
      Function.leftInverse_invFun Dots.Atlas.encode_inj _]

theorem all_val (hp : Function.Injective p) (k : ℤ) (v : Dots.Poly) :
    ∀ᶠ w in large, Dots.val (decoded p w) (Dots.Atlas.expandAll k v) =
      (k:ℝ) * (ev w.ψ (evaluate w p v)).re := by
  induction v with
  | nil => simp [Dots.Atlas.expandAll,evaluate,Dots.val]
  | cons z v ih =>
    filter_upwards [ih,one_val hp z k] with w hw h'
    simp only [Dots.Atlas.expandAll,Dots.val,List.flatMap_cons,Dots.total_append,evaluate,Dots.total_cons,ev_add,
      Complex.add_re,mul_add] at hw h' ⊢
    rw [hw,h']

theorem rest_val (hp : Function.Injective p) (l) :
    ∀ᶠ w in large, Dots.val (decoded p w) (Dots.Atlas.rest l) = -Dots.val (fun u => moment w (Dots.carry p u)) l := by
  induction l with
  | nil => simp [Dots.Atlas.rest,Dots.val]
  | cons a l ih =>
    filter_upwards [ih,all_val hp (-a.2) (Dots.pairsPoly a.1)] with w hw h'
    simp only [Dots.Atlas.rest,Dots.val,List.flatMap_cons,Dots.total_append,Dots.total_cons] at hw h' ⊢
    rw [hw,h',pairs_eval,Int.cast_neg,neg_mul,← neg_add]
    rfl

theorem fast_ok {T : Dots.Template} (h : Dots.Atlas.fast T) (hp : Function.Injective p) :
    ∀ᶠ w in large, full w (Dots.push p T.left) (Dots.push p T.right) =
      Dots.val (fun u => moment w (Dots.carry p u)) T.rhs := by
  filter_upwards [all_val hp 1 (Dots.product T.left T.right),rest_val hp T.rhs] with w hw h'
  have he := Dots.Atlas.clean_val (Dots.Atlas.expandAll 1 (Dots.product T.left T.right) ++ Dots.Atlas.rest T.rhs) (decoded p w)
  rw [List.isEmpty_iff.mp h] at he
  simp only [Dots.val,Dots.total_nil,Dots.total_append] at he hw h'
  rw [hw,h',product_eval,Int.cast_one,one_mul,← sub_eq_add_neg,eq_comm,sub_eq_zero] at he
  exact he

end XY.Square.Layers.Both.Atlas
