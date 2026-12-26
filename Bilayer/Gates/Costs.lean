module

public import Bilayer.Gates.Error
public import Bilayer.Seventh.Fee.Cost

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

/-! A single traversal accounts for the mask on low degrees and for every
term past the cut. Neither product rows nor coefficient lists occur in it. -/

abbrev Fee := ℕ × ℕ
abbrev Report := ℕ × List Ticket

def due (m : ℕ) : ℕ → List Fee → ℕ
  | _, [] => 0
  | q, a :: l =>
    if Nat.ble a.1 m then
      if Nat.beq (q%2) 0 then a.2 + due m (q/2) l else due m (q/2) l
    else a.2 + due m q l

theorem sum_reject (s : Units) (m q : ℕ) (V : Plan) :
    sumPlan s (reject m q V) = due m q (prices s V) := by
  induction V generalizing q with
  | nil => simp [sumPlan,reject,cap,later,votes,prices,due]
  | cons a V ih =>
    have high : Nat.ble (m+1) a.deg = !(Nat.ble a.deg m) := by
      apply Bool.eq_iff_iff.mpr
      rw [Nat.ble_eq,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Nat.ble_eq]
      omega
    simp only [sumPlan,reject,later,cap,prices,List.map_append,List.sum_append] at ih ⊢
    rw [List.filter_cons,List.filter_cons,high,List.map_cons,due]
    cases Nat.ble a.deg m <;> simp only [Bool.not_true,Bool.not_false,
      Bool.false_eq_true, ite_false, ite_true,List.map_cons,List.sum_cons]
    · rw [add_left_comm,ih]
    rw [votes]
    split
    · rw [List.map_cons,List.sum_cons,add_assoc,ih]
    exact ih _

def listPrice (s : Units) (L : List ℕ) (V : Plan) : List Report :=
  V.map fun a => (a.deg,tickets s L a)

def report (s : Units) (A : Ledger) : List Report :=
  A.map fun a => (a.term.deg,a.costs s)

def nonsplit (v : List Fee) : List Report :=
  v.map fun a => (a.1,[([],a.2)])

theorem report_marked (s : Units) (L : List ℕ) (V : Plan) :
    report s (marked L V) = listPrice s L V := by
  simp [report,marked,listPrice,comp_def]

theorem report_blind (s : Units) (V : Plan) :
    report s (blind V) = nonsplit (prices s V) := by
  simp [report,blind,nonsplit,prices,comp_def]

theorem report_append (s : Units) (A B : Ledger) :
    report s (A++B) = report s A ++ report s B :=
  List.map_append

def after (m : ℕ) (v : List Fee) := v.filter fun a => Nat.ble (m+1) a.1

theorem prices_later (s : Units) (m : ℕ) (V : Plan) :
    prices s (later m V) = after m (prices s V) := by
  simp [prices,later,after,List.filter_map,comp_def]

def combo (f : ℕ → ℕ → ℕ) (a b : Report) : Fee :=
  (a.1+b.1,price f a.2 b.2)

def productList (f : ℕ → ℕ → ℕ) (l r : List Report) :=
  l.flatMap fun a => r.map (combo f a)

theorem prices_tensor (s : Units) (A B : Ledger) :
    prices s (tensor A B) = productList productFee (report s A) (report s B) := by
  simp only [prices,tensor,productList,report,List.map_flatMap,List.flatMap_map,
    List.map_map,comp_def,billPair,revise,timesItem,combo]

end Bilayer.Triplet.Cluster.Diagram.Gates
