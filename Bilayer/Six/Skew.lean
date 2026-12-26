module

public import Bilayer.Six.Symbol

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

theorem skew (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (i : Pin ↪ Site P) (v w : Wave P) :
    prodR (twist a b c P i v) w = -prodR v (twist a b c P i w) := by
  have hr : chir (i a) (i b) (i c) = -chir (i a) (i c) (i b) :=
    chir_rev (i.injective.ne hac) (i.injective.ne hab) (i.injective.ne hbc.symm)
  rw [twist]
  conv_rhs => rw [hr]
  simp only [chir,LinearMap.sub_apply,mul_apply_eq_comp,LinearMap.neg_apply,negR_prod,
    sub_left,sub_right,scalar_adj,neg_neg,scalar_comm (i c) (i b)]

theorem mid_flip (hn : 12 < side n) (u : Wave (box n g))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (A B : Bond) :
    readOp hn u (rod A * twist a b c * rod B) =
    -readOp hn u (rod B * twist a b c * rod A) := by
  rw [readOp,readOp,← expect_neg_distrib]
  refine expect_congr rfl fun p _ => ?_
  let i := embed hn g p
  change prodR u (scalar (i A.1) (i A.2) (twist a b c _ i (scalar (i B.1) (i B.2) u))) =
    -prodR u (scalar (i B.1) (i B.2) (twist a b c _ i (scalar (i A.1) (i A.2) u)))
  rw [← scalar_adj,← scalar_adj (i B.1) (i B.2) u,← skew hab hac hbc,prodR_comm]

theorem read_flip (hn : 12 < side n) (u : Wave (box n g)) (A B C D : Bond) :
    readOp hn u (rod A * rod B * rod C * rod D) =
    readOp hn u (rod D * rod C * rod B * rod A) := by
  refine expect_congr rfl fun p _ => ?_
  simp only [avg,Pi.mul_apply,rod,mul_apply_eq_comp]
  rw [prodR_comm,scalar_adj,scalar_adj,scalar_adj,scalar_adj]

theorem quiet (hn : 12 < side n) (u : Wave (box n g))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (B : Bond)
    (h : Commute (twist a b c) (rod B)) :
    readOp hn u (twist a b c * rod B) = 0 := by
  rw [h.eq]
  unfold readOp
  refine expect_eq_zero fun p _ => ?_
  let i := embed hn g p
  change prodR u (scalar (i B.1) (i B.2) (twist a b c _ i u)) = 0
  have e := skew hab hac hbc i u (scalar (i B.1) (i B.2) u)
  have hh : twist a b c _ i (scalar (i B.1) (i B.2) u) =
      scalar (i B.1) (i B.2) (twist a b c _ i u) := by
    change (twist a b c * rod B) _ i u = (rod B * twist a b c) _ i u
    rw [h.eq]
  rw [hh,← scalar_adj (i B.1) (i B.2) u,prodR_comm] at e
  rw [← scalar_adj]
  linarith only [e]


end Reduce
end Bilayer.Dynamic.Six
