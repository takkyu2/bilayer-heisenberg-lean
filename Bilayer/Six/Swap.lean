module

public import Bilayer.Six.Four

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

theorem move_eq (i : Pin ↪ Site P) (x y a : Pin) :
    i (Equiv.swap x y a) = Equiv.swap (i x) (i y) (i a) := by
  by_cases hx : a=x
  · subst a
    simp
  by_cases hy : a=y
  · subst a
    simp
  rw [Equiv.swap_apply_of_ne_of_ne hx hy,
    Equiv.swap_apply_of_ne_of_ne (i.injective.ne hx) (i.injective.ne hy)]

theorem crossed_line (hn : 12 < side n) (hu : mass u = 1)
    (a b i j c d x y : Pin) (h : meet (x,y) (i,j) ∨ meet (x,y) (c,d)) :
    val u (crossed (a,b) (i,j) (c,d) (x,y)) =
      2 * 𝔼 p, line u (embed hn g p a) (embed hn g p b) (embed hn g p i)
        (embed hn g p j) (embed hn g p c) (embed hn g p d) (embed hn g p x) (embed hn g p y) := by
  rw [crossed_val hn hu _ h,readOp]
  congr 1
  refine expect_congr rfl fun p _ => ?_
  exact (scalar_adj _ _ _ _).symm

def exchange (i a b j c d x y : Pin) : Lin :=
  let t := Equiv.swap x y
  if meet (x,y) (i,j) ∨ meet (x,y) (c,d) then
    Lin.diff (crossed (a,b) (i,t j) (t c,t d) (x,y)) (crossed (a,b) (i,j) (c,d) (x,y))
  else []

theorem keeps_swap (x y k : Pin) (h : x=k ∨ y=k) :
    x=Equiv.swap x y k ∨ y=Equiv.swap x y k := by
  rcases h with rfl|rfl <;> simp

theorem keeps (i j c d x y : Pin) (h : meet (x,y) (i,j) ∨ meet (x,y) (c,d)) :
    meet (x,y) (i,Equiv.swap x y j) ∨
    meet (x,y) (Equiv.swap x y c,Equiv.swap x y d) := by
  simp only [meet] at *
  grind [keeps_swap]

theorem exchange_val (hn : 12 < side n) (hu : mass u = 1) {t : ℂ} (ht : ‖t‖ = 1)
    (ha : aligned t u) (i a b j c d x y : Pin) :
    val u (exchange i a b j c d x y) =
      2 * 𝔼 p, switch u (embed hn g p i) (embed hn g p a) (embed hn g p b)
        (embed hn g p j) (embed hn g p c) (embed hn g p d)
        (embed hn g p x) (embed hn g p y) := by
  simp only [exchange]
  split
  · rename_i h
    rw [val_diff,crossed_line hn hu _ _ _ _ _ _ _ _ (keeps _ _ _ _ _ _ h),
      crossed_line hn hu _ _ _ _ _ _ _ _ h,← mul_sub,← expect_sub_distrib]
    congr 1
    refine expect_congr rfl fun p _ => ?_
    rw [move_eq,move_eq,move_eq,switch_eq ht ha]
  rename_i h
  simp only [meet,not_or] at h
  rw [val_nil,eq_comm,mul_eq_zero_of_right]
  refine expect_eq_zero fun p _ => ?_
  exact switch_off ht ha _ _ _ ((embed hn g p).injective.ne (Ne.symm h.1.2.1))
    ((embed hn g p).injective.ne (Ne.symm h.1.2.2.2)) ((embed hn g p).injective.ne (Ne.symm h.2.1))
    ((embed hn g p).injective.ne (Ne.symm h.2.2.2.1)) ((embed hn g p).injective.ne (Ne.symm h.2.2.1))
    ((embed hn g p).injective.ne (Ne.symm h.2.2.2.2))


end Reduce
end Bilayer.Dynamic.Six
