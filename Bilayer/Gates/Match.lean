module

public import Bilayer.Gates.Side
public import Bilayer.Overlap.Response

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

variable {L : List ℕ} {X Y X' Y' : Plan}

def revise (a : Item) (cost : Units → ℕ) : Item := ⟨a.deg,a.rows,cost⟩

theorem paid_at (a : Item) (cost : Units → ℕ) :
    (revise a cost).Paid s n z t ↔ total (a.eval n z t) ≤ cash (cost s) := Iff.rfl

def rebill (L : List ℕ) (fee : Units → ℕ → ℕ → ℕ) (f : Item → Item → Item)
    (a b : Item) : Item :=
  revise (f a b) fun s => price (fee s) (tickets s L a) (tickets s L b)

abbrev leftRight (L : List ℕ) := rebill L contractBill Weighted.erase
abbrev spread (L : List ℕ) := rebill L (fun _ => scatterBill) scatter
abbrev pricedMul (L : List ℕ) := rebill L (fun _ => productFee) timesItem

theorem paired (hc : c.Fits n) (hr : Domain s z t) (L : List ℕ)
    (ha : a.Side c 0 east) (hb : b.Side c east 0) :
    (leftRight L a b).Paid s n z t ∧ (spread L a b).Paid s n z t := by
  have ha' := pay_side hr hc L ha (.inr rfl)
  have hb' := pay_side hr hc L hb (.inl rfl)
  rw [map_zero] at ha' hb'
  unfold leftRight spread rebill
  rw [paid_at,paid_at,eval_erase hc hr.pos t ha hb,eval_scatter hc hr.pos t ha hb]
  exact ⟨contract_le hr ha' hb',scatter_le hr ha' hb'⟩

theorem pay_pair (hc : c.Fits n) (hr : Domain s z t) (L : List ℕ)
    (hx : AtSide c 0 east X) (hy : AtSide c east 0 Y) :
    Paid s n z t (couple (leftRight L) X Y) ∧ Paid s n z t (couple (spread L) X Y) :=
  ⟨couple_paid (fun _ hi _ hj => (paired hc hr L (hx _ hi) (hy _ hj)).1),
   couple_paid (fun _ hi _ hj => (paired hc hr L (hx _ hi) (hy _ hj)).2)⟩

theorem pay_times (hr : Domain s z t) (L : List ℕ) (X Y : Plan) (n : ℕ) :
    Paid s n z t (couple (pricedMul L) X Y) := by
  refine couple_paid fun a _ b _ => ?_
  unfold pricedMul rebill
  rw [paid_at,eval_product]
  exact mult (unrestricted hr L n a) (unrestricted hr L n b)

/-- Only the numerical fields change. This keeps the old cancellation tables usable. -/
theorem unchanged {f f' : Item → Item → Item} (hx : Same X X') (hy : Same Y Y')
    (hf : ∀ j T d e k U p q, (f ⟨j,T,d⟩ ⟨k,U,p⟩).deg = (f' ⟨j,T,e⟩ ⟨k,U,q⟩).deg ∧
                             (f ⟨j,T,d⟩ ⟨k,U,p⟩).rows = (f' ⟨j,T,e⟩ ⟨k,U,q⟩).rows) :
    Same (couple f X Y) (couple f' X' Y') := by
  induction hx with
  | nil => exact .nil
  | @cons j T d e V W _ ih =>
    exact (hy.ap (F:=f ⟨j,T,d⟩) (G:=f' ⟨j,T,e⟩) (hf j T d e)).append ih

theorem same_value (h : Same X X') (n : ℕ) (z t : ℝ) :
    interpret n z t X = interpret n z t X' := by
  induction h with
  | nil => rfl
  | cons _ ih => rw [calc_cons',calc_cons',ih]; rfl

end Bilayer.Triplet.Cluster.Diagram.Gates
