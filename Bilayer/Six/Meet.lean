module

public import Bilayer.Six.Det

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

def meet (A B : Bond) : Prop :=
  A.1=B.1 ∨ A.1=B.2 ∨ A.2=B.1 ∨ A.2=B.2

instance (A B : Bond) : Decidable (meet A B) := by unfold meet; infer_instance

def orientPair (f : Pin → Pin → Pin → Lin) (A B : Bond) : Lin :=
  if A.1=B.1 then f A.1 A.2 B.2
  else if A.1=B.2 then f A.1 A.2 B.1
  else if A.2=B.1 then f A.2 A.1 B.2
  else f A.2 A.1 B.1

theorem not_meet (h : ¬meet A B) : Commute (rod A) (rod B) := by
  obtain ⟨a,b⟩ := A
  simp only [meet,not_or] at h
  by_cases he : a=b
  · subst b
    rw [loop]
    exact ((Commute.one_left _).add_left (Commute.one_left _)).add_left (Commute.one_left _)
  exact apart he h.1 h.2.1 h.2.2.1 h.2.2.2

theorem far_swap : far a b c (d,e) ↔ far a b c (e,d) := by
  simp only [far]
  tauto

theorem oriented {f : Pin → Pin → Pin → Lin}
    {p : Bond → Prop} (hs : ∀ a b, p (a,b) ↔ p (b,a))
    (ha : p A) (hb : p B) (hm : meet A B) (G : Expr → Expr → ℝ)
    (h : ∀ a b c, p (a,b) → p (a,c) → val u (f a b c) = G (rod (a,b)) (rod (a,c))) :
    val u (orientPair f A B) = G (rod A) (rod B) := by
  obtain ⟨a,b⟩ := A
  obtain ⟨c,d⟩ := B
  simp only [meet,orientPair] at hm ⊢
  split
  · rename_i e
    subst c
    exact h _ _ _ ha hb
  split
  · rename_i e
    subst d
    rw [rod_comm c a]
    exact h _ _ _ ha ((hs ..).mp hb)
  split
  · rename_i e
    subst c
    rw [rod_comm a b]
    exact h _ _ _ ((hs ..).mp ha) hb
  have he : b=d := by tauto
  subst d
  rw [rod_comm a b,rod_comm c b]
  exact h _ _ _ ((hs ..).mp ha) ((hs ..).mp hb)

def disconnected (a b c : Pin) (A B : Bond) : Lin :=
  if meet A B then orientPair (twoFar a b c) A B else []

theorem disconnected_val (hn : 12 < side n) (hu : mass u = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : far a b c A) (hb : far a b c B) :
    val u (disconnected a b c A B) =
      readOp hn u (twist a b c * rod A * rod B) := by
  unfold disconnected
  split
  · rename_i h
    exact oriented (fun _ _ => far_swap) ha hb h (fun x y => readOp hn u (twist a b c * x * y))
      fun _ _ _ => twoFar_val hn hu hab hac hbc
  rename_i h
  rw [val_nil,off hn u hab hac hbc ha hb (not_meet h)]


end Reduce
end Bilayer.Dynamic.Six
