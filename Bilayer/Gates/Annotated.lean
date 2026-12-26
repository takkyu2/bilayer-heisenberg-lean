module

public import Bilayer.Gates.Turns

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

/-- Only factors with short row expansions are split by their support.
For a large expanded product, use the already proven estimate without
constructing or sorting its formal list of rows. -/
structure Annotated where
  term : Item
  costs : Units → List Ticket

abbrev Ledger := List Annotated

def marked (L : List ℕ) (V : Plan) : Ledger :=
  V.map fun a => ⟨a,fun s => tickets s L a⟩

def blind (V : Plan) : Ledger :=
  V.map fun a => ⟨a,fun s => [([],a.price s)]⟩

def terms (Y : Ledger) : Plan := Y.map Annotated.term

def Supported (s : Units) (n : ℕ) (z t : ℝ) (Y : Ledger) : Prop :=
  ∀ a ∈ Y, Rates (wrap n) (fun _ => True) (a.costs s) (a.term.eval n z t)

variable {A B : Ledger}

theorem Supported.join (ha : Supported s n z t A) (hb : Supported s n z t B) :
    Supported s n z t (A ++ B) :=
  fun d hd => (List.mem_append.mp hd).elim (ha d) (hb d)

theorem use_marked (hr : Domain s z t) (n : ℕ) (L : List ℕ) (V : Plan) :
    Supported s n z t (marked L V) := by
  intro e he
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
  exact unrestricted hr L n a

theorem use_blind (hv : Paid s n z t V) : Supported s n z t (blind V) := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  exact Rates.one ⟨by simp,hv a ha⟩ trivial

@[simp] theorem shown_marked (L : List ℕ) (V : Plan) : terms (marked L V) = V := by
  simp [terms,marked,Function.comp_def]
@[simp] theorem shown_blind (V : Plan) : terms (blind V) = V := by
  simp [terms,blind,Function.comp_def]
@[simp] theorem shown_append (A B : Ledger) : terms (A ++ B) = terms A ++ terms B :=
  List.map_append

def billPair (a b : Annotated) :=
  revise (timesItem a.term b.term) fun s => price productFee (a.costs s) (b.costs s)

def tensor (A B : Ledger) : Plan := A.flatMap fun a => B.map (billPair a)

theorem pay_tensor (ha : Supported s n z t A) (hb : Supported s n z t B) :
    Paid s n z t (tensor A B) := by
  intro d hd
  obtain ⟨a,ha',hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hd
  unfold billPair
  rw [paid_at,eval_product]
  exact mult (ha _ ha') (hb _ hb')

theorem same_tensor (A B : Ledger) : Same (tensor A B) (timesPlan (terms A) (terms B)) := by
  have aux (a : Annotated) :
      Same (B.map (billPair a)) ((terms B).map (timesItem a.term)) := by
    induction B with
    | nil => exact .nil
    | cons b B ih => exact .cons ih
  induction A with
  | nil => exact .nil
  | cons a A ih => exact (aux a).append ih

theorem compose {X Y Z : Plan} (h : Same X Y) (h' : Same Y Z) : Same X Z := by
  induction h generalizing Z with
  | nil => exact h'
  | cons _ ih =>
    cases h' with
    | cons h => exact .cons (ih h)

end Bilayer.Triplet.Cluster.Diagram.Gates
