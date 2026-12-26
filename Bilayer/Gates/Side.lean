module

public import Bilayer.Gates.Rows
public import Bilayer.Stamp.Move
public import Bilayer.Gates.Dual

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

def tickets (s : Units) (L : List ℕ) (a : Item) := invoice s a.deg L a.rows

theorem side_sub {p r : Cell} (ha : a.Side c p r) (h : U ⊆ a.rows) :
    (item j U).Side c p r := by
  have hs : table U ⊆ table a.rows := List.map_subset _ h
  rcases ha with ⟨hv,hp,hr⟩
  exact ⟨List.all_eq_true.mpr fun e he => List.all_eq_true.mp hv _ (hs he),
    List.all_eq_true.mpr fun e he => List.all_eq_true.mp hp _ (hs he),
    List.all_eq_true.mpr fun e he => List.all_eq_true.mp hr _ (hs he)⟩

theorem pay_side {p r : Cell} (hr : Domain s z t) (hc : c.Fits n)
    (L : List ℕ) (ha : a.Side c p r) (hb : r = 0 ∨ r = east) :
    Rates (wrap n) (source (wrap n p) (wrap n r)) (tickets s L a) (a.eval n z t) :=
  pay_rows hr L a.deg (closed_source _ _) fun _ hu =>
    (side_sub (j:=a.deg) ha hu).one hc hr.pos t hb

theorem unrestricted (hr : Domain s z t) (L : List ℕ) (n : ℕ) (a : Item) :
    Rates (wrap n) (fun _ => True) (tickets s L a) (a.eval n z t) :=
  pay_rows hr L a.deg (fun _ _ => trivial) fun _ _ => trivial

def allowed (c : Chart) (L : List ℕ) :=
  L.all fun k => safe c (pt k) && !(k == origin) && !(k == right)

theorem skip_both {L : List ℕ} (hd : allowed c L) (hc : c.Fits n) (s : Units) (a : Item) :
    skip (wrap n) 0 (ex n) (tickets s L a) := by
  apply skip_invoice
  intro k hk
  have h := List.all_eq_true.mp hd k hk
  simp only [Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at h
  have hl := left_visible hc k h.1.1
  have hr := right_visible hc k h.1.1
  rw [pt_origin,map_zero] at hl
  rw [pt_right] at hr
  exact ⟨mt hl.mp h.1.2, mt hr.mp h.2⟩

end Bilayer.Triplet.Cluster.Diagram.Gates
