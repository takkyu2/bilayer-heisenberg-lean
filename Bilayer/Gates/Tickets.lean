module

public import Bilayer.Contour.Column.Touch

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Gates
open Function Translation Compact Weighted Slices Overlap Stamp

variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows} {a b : Item}
variable {α : Cell → R} {x y : Poly R}

/-- Each occupied site in the list gives a reason to discard a product. -/
abbrev Ticket := List ℕ × ℕ

def Covered (α : Cell → R) (a : Ticket) (x : Poly R) : Prop :=
  (∀ k ∈ a.1, Filled (α (pt k)) x) ∧ total x ≤ cash a.2

inductive Rates (α : Cell → R) (P : Poly R → Prop) : List Ticket → Poly R → Prop
  | nil : Rates α P [] 0
  | cons {x y : Poly R} {a : Ticket} {l : List Ticket} (hc : Covered α a x) (hp : P x)
      (hl : Rates α P l y) : Rates α P (a::l) (x+y)

variable {P Q : Poly R → Prop} {a₁ a₂ : Ticket} {l r : List Ticket}

theorem Rates.one (hx : Covered α a₁ x) (hp : P x) : Rates α P [a₁] x := by
  simpa using Rates.cons hx hp Rates.nil

theorem Rates.append (hx : Rates α P l x) (hy : Rates α P r y) :
    Rates α P (l++r) (x+y) := by
  induction hx with
  | nil => simpa using hy
  | cons ha hp _ ih =>
    rw [List.cons_append,add_assoc]
    exact .cons ha hp ih

theorem Rates.bound (hx : Rates α P l x) {f : Poly R → Poly R} {cost : Ticket → ℕ}
    (h0 : f 0 = 0) (hs : ∀ a b, f (a+b) = f a + f b)
    (hp : ∀ {a u}, a ∈ l → Covered α a u → P u → total (f u) ≤ cash (cost a)) :
    total (f x) ≤ cash (l.map cost).sum := by
  induction hx with
  | nil => simp [h0,cash]
  | cons ha hu h ih =>
    rw [hs,List.map_cons,List.sum_cons,cash_add]
    exact (total_add ..).trans (add_le_add (hp List.mem_cons_self ha hu)
      (ih (fun h => hp (List.mem_cons_of_mem _ h))))

def clash (a b : Ticket) := a.1.any fun k => b.1.contains k

theorem overlap {a b : Ticket} (hx : Covered α a x) (hy : Covered α b y)
    (hc : clash a b) : ∃ k ∈ a.1, k ∈ b.1 ∧ Filled (α (pt k)) x ∧ Filled (α (pt k)) y := by
  obtain ⟨k,hk,hk'⟩ := List.any_eq_true.mp hc
  have hu := List.contains_iff_mem.mp hk'
  exact ⟨k,hk,hu,hx.1 k hk,hy.1 k hu⟩

theorem overlap_mul {a b : Ticket} (hx : Covered α a x) (hy : Covered α b y)
    (hc : clash a b) : x*y = 0 := by
  obtain ⟨k,_,_,ha,hb⟩ := overlap hx hy hc
  exact ha.mul_zero hb

def price (fee : ℕ → ℕ → ℕ) (l r : List Ticket) :=
  (l.map fun a => (r.map fun b => if clash a b then 0 else fee a.2 b.2).sum).sum

theorem pair {f : Poly R → Poly R → Poly R} (hx : Rates α P l x) (hy : Rates α Q r y)
    {fee : ℕ → ℕ → ℕ}
    (h0 : ∀ b, f 0 b = 0) (h0' : ∀ a, f a 0 = 0)
    (hl : ∀ a b c, f (a+b) c = f a c + f b c)
    (hr : ∀ a b c, f a (b+c) = f a b + f a c)
    (hc : ∀ {a b u v}, a ∈ l → Covered α a u → Covered α b v → P u → Q v →
      clash a b → f u v = 0)
    (ht : ∀ {j k u v}, P u → Q v → total u ≤ cash j → total v ≤ cash k →
      total (f u v) ≤ cash (fee j k)) :
    total (f x y) ≤ cash (price fee l r) := by
  unfold price
  refine hx.bound (f:=fun a => f a y) (h0 _) (fun a b => hl a b _) ?_
  intro a u hmem ha hu
  refine hy.bound (f:=f u) (h0' _) (hr _) ?_
  intro b v _ hb hv
  split
  next h => simp [hc hmem ha hb hu hv h,cash]
  next => exact ht hu hv ha.2 hb.2

theorem mult (hx : Rates α P l x) (hy : Rates α Q r y) :
    total (x*y) ≤ cash (price productFee l r) := by
  refine pair (f:=fun a b => a*b) hx hy zero_mul mul_zero add_mul mul_add
    (fun _ h k _ _ => overlap_mul h k) ?_
  intro i j a b _ _ ha hb
  exact (total_mul ..).trans ((mul_le_mul ha hb (total_nonneg _) (cash_nonneg _)).trans
    (cash_product ..))

end Bilayer.Triplet.Cluster.Diagram.Gates
