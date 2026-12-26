module

public import Bilayer.Layer.Walls

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Layer
open Translation Response Bilayer.Order Bilayer.Dynamic Pole
open XY.Square.Bands hiding basis

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {I : Mode n → Rule}
set_option maxHeartbeats 620000

abbrev Bar := CellIndex × ℤ

def windowRow (current s b : Bool) (L : List Bar) : Lin :=
  L.flatMap fun i => L.flatMap fun j =>
    Lin.mul (i.2 * j.2) (wallRow current s b i.1 j.1)

theorem list_sum {α : Type} (u : Wave (box n g)) (L : List α) (F : α → Lin) :
    Lin.val u (L.flatMap F) = ∑ i : Fin L.length, Lin.val u (F (L.get i)) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons,Lin.val_append,ih,List.length_cons,Fin.sum_univ_succ,
      List.get_cons_zero]
    rfl

theorem window_valid (current s b : Bool) (L : List Bar)
    (h : L.all (fun a => nearWall current a.1)) :
    Flips.Valid (windowRow current s b L) := by
  intro n g u hn hg hu
  let r : Fin L.length → CellIndex := fun i => (L.get i).1
  let f : Fin L.length → ℝ := fun i => (L.get i).2
  have ha (i : Fin L.length) : nearWall current (r i) :=
    List.all_eq_true.mp h _ (List.get_mem L i)
  have hN : 6 ≤ n := by unfold side at hn; omega
  have hr (i : Fin L.length) : current.toNat + (r i).1 + current.toNat ≤ n := by
    have hi := ha i
    simp only [nearWall,decide_eq_true_eq] at hi
    cases current <;> simp only [Bool.toNat_true,Bool.toNat_false] at * <;> omega
  have hval : Lin.val u (windowRow current s b L) =
      192 * ((-1:ℝ)^current.toNat *
        rowForm current.toNat b r f (branchInput u (2*current.toNat) s)) := by
    rw [windowRow,list_sum,rowForm,XY.Square.Bands.form,mul_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [list_sum,mul_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    change Lin.val u (Lin.mul ((L.get i).2 * (L.get j).2)
      (wallRow current s b (r i) (r j))) = _
    rw [Lin.val_mul,wall_val hn hg hu current s b (ha i) (ha j),Int.cast_mul]
    dsimp only [f]
    ring
  rw [hval]
  exact mul_nonneg (by norm_num) (branch_even (by omega) hg hu s b current.toNat r f hr)

structure Window where
  current : Bool
  upper : Bool
  sine : Bool
  bars : List Bar

def Window.ready (w : Window) := w.bars.all (fun a => nearWall w.current a.1)

def Window.row (w : Window) := windowRow w.current w.upper w.sine w.bars

def windows (W : List Window) := Lin.compact (W.flatMap Window.row)

theorem windows_valid (W : List Window) (h : W.all Window.ready) : Flips.Valid (windows W) := by
  intro n g u hn hg hu
  rw [windows,Lin.val_compact,list_sum]
  apply sum_nonneg
  intro i _
  exact window_valid _ _ _ _ (List.all_eq_true.mp h _ (List.get_mem W i)) hn hg hu

end Bilayer.Layer
