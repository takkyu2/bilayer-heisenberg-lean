module

public import Bilayer.Flips.Extend
public import Bilayer.Station.Symmetry

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Station
open Translation Response Bilayer.Order Bilayer.Dynamic
open Signal

variable {n : ℕ} {g : ℝ} {v : Wave (box n g)}

abbrev Entry := Addr × Addr × ℤ

def inside (i : Addr) :=
  decide (|i.1.1| ≤ 5 ∧ |i.1.2| ≤ 5 ∧ home ≠ i)

theorem within {i : Addr} : inside i = true ↔ Close 5 i ∧ home ≠ i := by
  simp [inside,Close,Pauli.Patch.Inside,and_assoc]

def linear : Entry → Lin
  | (i,j,t) =>
    if inside i && inside j then Lin.mul t (equality home i home j) else []

theorem linear_zero (hn : 12 < side n) (hg : 0 ≤ g) (hv : Ground (box n g) v)
    (e : Entry) : Lin.val v (linear e) = 0 := by
  obtain ⟨i,j,t⟩ := e
  rw [linear]
  split
  next h =>
    simp only [Bool.and_eq_true,within] at h
    rw [Lin.val_mul,no_cost hn hg hv (close_home 5) h.1.1 (close_home 5) h.2.1 h.1.2 h.2.2, mul_zero]
  simp [Lin.val]

def family (es : List Entry) : Lin := es.flatMap linear

theorem family_zero (hn : 12 < side n) (hg : 0 ≤ g) (hv : Ground (box n g) v)
    (es : List Entry) : Lin.val v (family es) = 0 := by
  induction es with
  | nil => simp [family,Lin.val]
  | cons e es ih =>
    rw [family,List.flatMap_cons,← family,Lin.val_append,linear_zero hn hg hv,ih,zero_add]

theorem add_family {p : Price} {q : Weights} {s : Totals} {m y z : Lin} {a : ℤ}
    (es : List Entry) (h : (point p q s m y a).Holds)
    (hcalc : Lin.compact (y ++ family es) = z) : (point p q s m z a).Holds := by
  rw [← hcalc]
  exact Dynamic.Flips.extend h (fun hn hg hv => (family_zero hn hg hv es).ge)

end Bilayer.Station
