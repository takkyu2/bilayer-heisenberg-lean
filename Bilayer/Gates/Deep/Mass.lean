module

public import Bilayer.Gates.Deep.Compute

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

/-! The tensor term contains many pairs of small integer fees. Only one
rounding unit per pair is needed to bound their sum by a bilinear form. -/

def mass (c : List ℕ → ℕ) (l : List Ticket) := (l.map fun a => c a.1 * a.2).sum

@[simp] theorem mass_nil (c : List ℕ → ℕ) : mass c [] = 0 := rfl

@[simp] theorem mass_cons (c : List ℕ → ℕ) (a : Ticket) (l : List Ticket) :
    mass c (a::l) = c a.1 * a.2 + mass c l := rfl

@[simp] theorem mass_append (c : List ℕ → ℕ) (l r : List Ticket) :
    mass c (l++r) = mass c l + mass c r := by simp [mass]

theorem mass_combine (c : List ℕ → ℕ) (a : Ticket) (l : List Ticket) :
    mass c (combine a l) = c a.1 * a.2 + mass c l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [combine]
    split
    next h =>
      simp only [mass_cons,mul_add,eq_of_beq h,add_assoc]
    next => rw [mass_cons,ih,add_left_comm,mass_cons]

theorem mass_collect (c : List ℕ → ℕ) (l : List Ticket) :
    mass c (collect l) = mass c l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change mass c (combine a (collect l)) = _
    rw [mass_combine,ih,mass_cons]

def free (k : List ℕ) (r : List Ticket) :=
  mass (fun j => if clash (k,0) (j,0) then 0 else 1) r

def gross (l r : List Ticket) := mass (fun k => free k r) l

@[simp] theorem gross_append (l r v : List Ticket) :
    gross (l++r) v = gross l v + gross r v := mass_append ..

@[simp] theorem gross_add (l r v : List Ticket) :
    gross l (r++v) = gross l r + gross l v := by
  induction l with
  | nil => simp [gross]
  | cons a l ih =>
    unfold gross at *
    simp only [mass_cons,ih]
    rw [show free a.1 (r++v) = free a.1 r + free a.1 v from mass_append ..,add_mul]
    omega

theorem gross_collect (l r : List Ticket) : gross (collect l) (collect r) = gross l r := by
  unfold gross
  rw [mass_collect]
  simp only [free,mass_collect]

def pairs (a : Ticket) (r : List Ticket) :=
  (r.map fun b => if clash a b then 0 else productFee a.2 b.2).sum

theorem pairs_bound (a : Ticket) (r : List Ticket) :
    pairs a r * unit ≤ free a.1 r * a.2 + r.length * unit := by
  induction r with
  | nil => simp [pairs]
  | cons b r ih =>
    change ((if clash a b then 0 else productFee a.2 b.2) + pairs a r)*unit ≤
      ((if clash a b then 0 else 1)*b.2 + free a.1 r)*a.2 + (r.length+1)*unit
    have h := Nat.div_mul_le_self (a.2*b.2) unit
    split
    · simp only [zero_add,zero_mul,add_mul,one_mul]
      omega
    · simp only [productFee,add_mul,one_mul]
      rw [mul_comm b.2 a.2]
      omega

theorem price_bound (l r : List Ticket) :
    price productFee l r * unit ≤ gross l r + l.length * r.length * unit := by
  induction l with
  | nil => simp [price]
  | cons a l ih =>
    change (pairs a r + price productFee l r)*unit ≤
      free a.1 r*a.2 + gross l r + (l.length+1)*r.length*unit
    rw [add_mul,add_mul,one_mul,add_mul]
    exact (add_le_add (pairs_bound a r) ih).trans_eq (by omega)

end Deep

end Bilayer.Triplet.Cluster.Diagram.Gates
