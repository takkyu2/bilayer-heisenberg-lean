module

public import Bilayer.Gates.Deep.Mass

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Gates
open Function Translation Diagram.Compact Weighted Slices Overlap Stamp

variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows} {a b : Item}
variable {α : Cell → R} {x y : Poly R}

namespace Deep

def sectionSum (r : List Fee) := (r.map Prod.snd).sum

@[simp] theorem sectionSum_nil : sectionSum [] = 0 := rfl
@[simp] theorem sectionSum_cons (a : Fee) (l : List Fee) :
    sectionSum (a::l) = a.2 + sectionSum l := rfl
@[simp] theorem sectionSum_append (l r : List Fee) :
    sectionSum (l++r) = sectionSum l + sectionSum r := by simp [sectionSum]

def flat (l : List Report) := l.flatMap Prod.snd

@[simp] theorem flat_cons (a : Report) (l : List Report) :
    flat (a::l) = a.2 ++ flat l := rfl

@[simp] theorem flat_append (l r : List Report) :
    flat (l ++ r) = flat l ++ flat r := by simp only [flat,List.flatMap_append]

@[simp] theorem gross_empty (l : List Ticket) : gross l [] = 0 := by
  simp [gross,mass,free]

theorem row_sum (a : Report) (r : List Report) :
    sectionSum (r.map (combo productFee a)) * unit ≤
      gross a.2 (flat r) + a.2.length * (flat r).length * unit := by
  induction r with
  | nil => simp [flat]
  | cons b r ih =>
    rw [List.map_cons,sectionSum_cons,flat_cons,gross_add,List.length_append]
    change (price productFee a.2 b.2 + _)*unit ≤ _
    rw [add_mul,mul_add,add_mul]
    exact (add_le_add (price_bound a.2 b.2) ih).trans_eq (by omega)

theorem grid_sum (l r : List Report) :
    sectionSum (productList productFee l r) * unit ≤
      gross (flat l) (flat r) + (flat l).length * (flat r).length * unit := by
  induction l with
  | nil => simp [productList,flat]
  | cons a l ih =>
    rw [flat_cons,gross_append,List.length_append]
    change sectionSum (r.map (combo productFee a) ++ productList productFee l r) * unit ≤ _
    rw [sectionSum_append,add_mul,add_mul,add_mul]
    exact (add_le_add (row_sum a r) ih).trans_eq (by omega)

def remaining (m : ℕ) : ℕ → List Fee → ℕ
  | q, [] => q
  | q, a :: l => remaining m (if Nat.ble a.1 m then q/2 else q) l

def saving (m : ℕ) : ℕ → List Fee → ℕ
  | _, [] => 0
  | q, a :: l =>
    if Nat.ble a.1 m then
      if Nat.beq (q%2) 0 then saving m (q/2) l else a.2 + saving m (q/2) l
    else saving m q l

theorem due_add (m q : ℕ) (l r : List Fee) :
    due m q (l++r) = due m q l + due m (remaining m q l) r := by
  induction l generalizing q with
  | nil => simp [due,remaining]
  | cons a l ih =>
    simp only [List.cons_append,due,remaining]
    split_ifs <;> simp only [ih,add_assoc]

theorem due_save (m q : ℕ) (l : List Fee) :
    due m q l + saving m q l = sectionSum l := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih =>
    rw [due,saving,sectionSum_cons]
    split_ifs <;> (have := ih q; have := ih (q/2); omega)

end Deep

end Bilayer.Triplet.Cluster.Diagram.Gates
