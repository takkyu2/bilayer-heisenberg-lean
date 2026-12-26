module

public import Bilayer.Six.Volume

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Dynamic.Six
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open Fourth

variable {P : Period} {n : ℕ} {g : ℝ} {u : Wave (box n g)}

set_option maxHeartbeats 1800000

namespace Reduce

abbrev Pin := {x : Addr // Near x}
abbrev Bond := Pin × Pin
abbrev Expr := (P : Period) → (Pin ↪ Site P) → Op P

def embed (hn : 12 < side n) (g : ℝ) (p : Pose n) : Pin ↪ Site (box n g) where
  toFun x := view p x.val
  inj' := fun a b h => Subtype.ext ((view_inj hn p a.2 b.2).mp h)

def rod (A : Bond) : Expr := fun _ i => scalar (i A.1) (i A.2)
def twist (a b c : Pin) : Expr := fun _ i => chir (i a) (i b) (i c)
def readOp (hn : 12 < side n) (u : Wave (box n g)) (x : Expr) :=
  𝔼 p : Pose n, avg u (x _ (embed hn g p))

variable {a b c d e f : Pin} {A B C D : Bond} {x y z : Expr}
variable {hn : 12 < side n}

@[simp] theorem read_add (hn : 12 < side n) (u : Wave (box n g)) (x y : Expr) :
    readOp hn u (x+y) = readOp hn u x + readOp hn u y := by
  simp only [readOp,Pi.add_apply,avg,LinearMap.add_apply,add_right,expect_add_distrib]

@[simp] theorem read_sub (hn : 12 < side n) (u : Wave (box n g)) (x y : Expr) :
    readOp hn u (x-y) = readOp hn u x - readOp hn u y := by
  simp only [readOp,Pi.sub_apply,avg,LinearMap.sub_apply,sub_right,expect_sub_distrib]

@[simp] theorem read_neg (hn : 12 < side n) (u : Wave (box n g)) (x : Expr) :
    readOp hn u (-x) = -readOp hn u x := by
  simp only [readOp,Pi.neg_apply,avg,LinearMap.neg_apply,negR_prod,expect_neg_distrib]

def pair (A B : Bond) := revive (Lin.f A.1 A.2 B.1 B.2)
/-- Flip the middle bond if this brings a repeated site into the two triples.
Thus the 6-site labels are reserved for fully disjoint bonds. -/
def three (A B C : Bond) :=
  if hits A.1 A.2 B.1 B.2 C.1 C.2 then product A.1 A.2 B.1 B.2 C.1 C.2
  else product A.1 A.2 B.2 B.1 C.1 C.2

theorem pair_val (hn : 12 < side n) (hu : mass u = 1) (A B : Bond) :
    val u (pair A B) = readOp hn u (rod A * rod B) := by
  rw [pair,val_revive,Lin.val_f hn hu,readOp,F]
  refine expect_congr rfl fun p _ => ?_
  exact scalar_adj _ _ _ _

theorem three_val (hn : 12 < side n) (hu : mass u = 1) (A B C : Bond) :
    val u (three A B C) = readOp hn u (rod A * rod B * rod C) := by
  unfold three
  split
  · rw [product_val hn hu A.1.2 A.2.2 B.1.2 B.2.2 C.1.2 C.2.2,T,readOp]
    refine expect_congr rfl fun p _ => ?_
    exact scalar_adj _ _ _ _
  rw [product_val hn hu A.1.2 A.2.2 B.2.2 B.1.2 C.1.2 C.2.2,T,readOp]
  refine expect_congr rfl fun p _ => ?_
  refine (Fourth.middle u _ _ _ _ _ _).trans ?_
  exact scalar_adj _ _ _ _

theorem rod_comm (a b : Pin) : rod (a,b) = rod (b,a) := by
  funext P i
  exact scalar_comm _ _

theorem twist_eq (a b c : Pin) : twist a b c = rod (a,b) * rod (a,c) - rod (b,c) := rfl

theorem turn (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    twist b c a = twist a b c := by
  funext P i
  exact chir_turn (i.injective.ne hab) (i.injective.ne hac) (i.injective.ne hbc)

theorem slide (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (d : Pin) :
    twist a b c * rod (a,d) =
      rod (a,b) * rod (c,d) - rod (a,c) * rod (b,d) + twist b c d := by
  funext P i
  exact chir_slide (i.injective.ne hab) (i.injective.ne hac) (i.injective.ne hbc) _


end Reduce
end Bilayer.Dynamic.Six
