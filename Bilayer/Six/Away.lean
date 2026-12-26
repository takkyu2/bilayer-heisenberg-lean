module

public import Bilayer.Six.Skew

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

def far (a b c : Pin) (A : Bond) :=
  a ≠ A.1 ∧ a ≠ A.2 ∧ b ≠ A.1 ∧ b ≠ A.2 ∧ c ≠ A.1 ∧ c ≠ A.2
instance (a b c : Pin) (A : Bond) : Decidable (far a b c A) := by
  unfold far
  infer_instance

theorem apart (hab : a ≠ b) (ha : a ≠ A.1) (ha' : a ≠ A.2)
    (hb : b ≠ A.1) (hb' : b ≠ A.2) : Commute (rod (a,b)) (rod A) := by
  unfold Commute SemiconjBy
  funext P i
  exact (commute_apart (i.injective.ne hab) (i.injective.ne ha.symm)
    (i.injective.ne hb.symm) (i.injective.ne ha'.symm) (i.injective.ne hb'.symm)).eq

theorem far_commutes (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : far a b c A) :
    Commute (twist a b c) (rod A) := by
  obtain ⟨ha,ha',hb,hb',hc,hc'⟩ := h
  rw [twist_eq]
  exact ((apart hab ha ha' hb hb').mul_left (apart hac ha ha' hc hc')).sub_left
    (apart hbc hb hb' hc hc')

theorem off (hn : 12 < side n) (u : Wave (box n g))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : far a b c A) (hb : far a b c B) (h : Commute (rod A) (rod B)) :
    readOp hn u (twist a b c * rod A * rod B) = 0 := by
  have he := mid_flip hn u hab hac hbc A B
  rw [← (far_commutes hab hac hbc ha).eq,← (far_commutes hab hac hbc hb).eq,mul_assoc,
    h.eq,← mul_assoc] at he
  rw [mul_assoc,h.eq,← mul_assoc]
  linarith only [he]


end Reduce
end Bilayer.Dynamic.Six
