module

public import Bilayer.Six.Bridge

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Dynamic.Six
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open Fourth

variable {P : Period} {n : ℕ} {g : ℝ} {u : Wave (box n g)}
namespace Reduce
variable {a b c d e f : Pin} {A B C D : Bond} {x y z : Expr}
variable {hn : 12 < side n} {hu : mass u = 1}
set_option maxHeartbeats 1800000

def adjacent (s : Bool) (A B U V : Bond) :=
  orientPair (joint s A B) U V

theorem adjacent_val (hn : 12 < side n) (hu : mass u = 1)
    (s : Bool) (A B : Bond) (h : meet C D) :
    val u (adjacent s A B C D) = readOp hn u (sandwich s A B (rod C * rod D)) :=
  oriented (p := fun _ => True) (fun _ _ => Iff.rfl) trivial trivial h
    (fun x y => readOp hn u (sandwich s A B (x * y))) fun a b c _ _ =>
      joint_val hn hu s A B a b c

/-- At least one of the two right-hand bonds meets the final exchange.
This invariant follows from taking the commutator on that arm. -/
def four (A B C D : Bond) :=
  if meet D C then adjacent false B A D C else adjacent true C A D B

theorem four_val (hn : 12 < side n) (hu : mass u = 1)
    (A : Bond) (h : meet D B ∨ meet D C) :
    val u (four A B C D) = readOp hn u (rod A * rod B * rod C * rod D) := by
  rw [four,read_flip]
  split
  · rename_i he
    exact adjacent_val hn hu false B A he
  rename_i he
  rw [adjacent_val hn hu true C A (h.resolve_right he),(not_meet he).eq]
  simp only [sandwich,↓reduceIte,mul_assoc]

def crossed (A B C D : Bond) :=
  if D.1=D.2 then Lin.mul 2 (three A B C)
  else four A B C D ++ three A B C

def trade (D : Bond) : Expr := fun _ i => perm (i D.1) (i D.2)

theorem twice_trade (D : Bond) :
    trade D + trade D = if D.1=D.2 then 1+1 else rod D + 1 := by
  obtain ⟨a,b⟩ := D
  simp only
  split
  · subst b
    funext P i
    change perm (i a) (i a) + perm (i a) (i a) = 1 + 1
    have h : perm (i a) (i a) = 1 := by
      apply LinearMap.ext
      intro v
      funext σ
      simp [perm_apply]
    rw [h]
  rename_i hab
  funext P i
  change perm (i a) (i b) + perm (i a) (i b) = scalar (i a) (i b) + 1
  rw [scalar_swap (i.injective.ne hab),sub_add_cancel]

theorem crossed_val (hn : 12 < side n) (hu : mass u = 1)
    (A : Bond) (h : meet D B ∨ meet D C) :
    val u (crossed A B C D) =
      2 * readOp hn u (rod A * rod B * rod C * trade D) := by
  rw [two_mul,← read_add,← mul_add,twice_trade,crossed]
  split
  · simp only [val_mul,Int.cast_ofNat,three_val hn hu,mul_add,mul_one,read_add,two_mul]
  rw [val_append,four_val hn hu A h,three_val hn hu,mul_add,mul_one,read_add]


end Reduce
end Bilayer.Dynamic.Six
