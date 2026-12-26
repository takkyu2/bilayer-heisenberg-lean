module

public import Bilayer.Six.Meet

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

/-- The flag selects the side on which the unused fourth bond occurs. -/
def put (s : Bool) (B : Bond) (x : Expr) :=
  if s then rod B * x else x * rod B

def fit (s : Bool) (B : Bond) (A C : Bond) :=
  if s then three B A C else three A C B

def hook (s : Bool) (B : Bond) (a b c d : Pin) :=
  Lin.diff (fit s B (a,b) (c,d)) (fit s B (a,c) (b,d)) ++
    Lin.diff (fit s B (b,c) (b,d)) (if s then pair B (c,d) else pair (c,d) B)

theorem hook_val (hn : 12 < side n) (hu : mass u = 1)
    (s : Bool) (B : Bond) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (d : Pin) :
    val u (hook s B a b c d) =
      readOp hn u (put s B (twist a b c * rod (a,d))) := by
  rw [slide hab hac hbc,twist_eq b c d]
  cases s <;> simp only [put,hook,fit,Bool.false_eq_true,↓reduceIte,
    val_append,val_diff,three_val hn hu,pair_val hn hu,add_mul,mul_add,sub_mul,mul_sub,
    read_add,read_sub,mul_assoc]

def close (s : Bool) (B : Bond) (a b c : Pin) (A : Bond) : Lin :=
  if a=A.1 then hook s B a b c A.2
  else if a=A.2 then hook s B a b c A.1
  else if b=A.1 then hook s B b c a A.2
  else if b=A.2 then hook s B b c a A.1
  else if c=A.1 then hook s B c a b A.2
  else hook s B c a b A.1

theorem close_val (hn : 12 < side n) (hu : mass u = 1)
    (s : Bool) (B : Bond) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : ¬far a b c A) :
    val u (close s B a b c A) =
      readOp hn u (put s B (twist a b c * rod A)) := by
  obtain ⟨d,e⟩ := A
  simp only [close,far] at h ⊢
  split
  · subst d
    exact hook_val hn hu s B hab hac hbc e
  split
  · subst e
    rw [rod_comm d a]
    exact hook_val hn hu s B hab hac hbc d
  rw [← turn hab hac hbc]
  split
  · subst d
    exact hook_val hn hu s B hbc hab.symm hac.symm e
  split
  · subst e
    rw [rod_comm d b]
    exact hook_val hn hu s B hbc hab.symm hac.symm d
  rw [← turn hbc hab.symm hac.symm]
  split
  · subst d
    exact hook_val hn hu s B hac.symm hbc.symm hab e
  have hce : c=e := by tauto
  subst e
  rw [rod_comm d c]
  exact hook_val hn hu s B hac.symm hbc.symm hab d


end Reduce
end Bilayer.Dynamic.Six
