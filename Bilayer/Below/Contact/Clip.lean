module

public import Bilayer.Seventh.Fee.Cost
public import Bilayer.Stamp.Balance

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp.Contact
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker

variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m k : ℕ} {s : Weighted.Units} {z t : ℝ}
variable {α β : Cell → R} {D : Finset R} {V W : Plan} {p r : ℕ}

/-! Erase a known occupied site before forming the Cartesian products
of the high-degree tail. No injectivity of the coordinate maps is needed. -/

def eraseRows (k : ℕ) (T : Rows) : Rows :=
  T.filter fun e => !(sites e.2).contains k

theorem eraseRows_value (hk : α (pt k) ∈ D) (z : ℝ) (T : Rows) :
    prune D (amountAt α z T) = prune D (amountAt α z (eraseRows k T)) := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    by_cases he : k ∈ sites e.2
    · have hu : prune D ((e.1:ℂ) • net α z e.2) = 0 :=
        removed (e:=.one e) he hk
      rw [amountAt_cons,map_add,hu,zero_add,ih]
      simp [eraseRows,he]
    · have ht : eraseRows k (e::T) = e :: eraseRows k T := by simp [eraseRows,he]
      rw [ht,amountAt_cons,amountAt_cons,map_add,map_add,ih]

theorem regroup (h : Domain s z t) (α : Cell → R) (D : Finset R) (T : Rows) (j : ℕ) :
    t^j * total (prune D (amountAt α z T)) ≤ cash (grouped s j T) := by
  rw [← merged,grouped]
  simpa using pruned_list (D:=D) (B:=∅) (α:=α) h (by simp) j [] [] (mergeTerms T)

def reindex (α : Cell → R) (f : ℕ → ℕ) : Cell → R :=
  Function.extend pt (fun a => α (pt (f a))) α

omit [Fintype R] [DecidableEq R] in
theorem reindex_pt (α : Cell → R) (f : ℕ → ℕ) (a : ℕ) :
    reindex α f (pt a) = α (pt (f a)) := pt_inj.extend_apply _ _ _

theorem change_net (α : Cell → R) (f : ℕ → ℕ) (z : ℝ) (w : Pairs) :
    net α z (change f w) = net (reindex α f) z w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [change,List.map_cons,← change,net_cons,net_cons,ih]
    simp only [Prod.map_fst,Prod.map_snd,reindex_pt]

theorem change_amount (α : Cell → R) (f : ℕ → ℕ) (z : ℝ) (T : Rows) :
    amountAt α z (relist f T) = amountAt (reindex α f) z T := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    rw [relist,List.map_cons,← relist,amountAt_cons,amountAt_cons,ih]
    simp only [change_net]

def clipped (k : ℕ) (s : Units) (V : Plan) : List (ℕ × ℕ) :=
  V.map fun a => (a.deg, grouped s a.deg (eraseRows k a.rows))

def covered (α : Cell → R) (z t : ℝ) (D : Finset R) (a : Item) (b : ℕ × ℕ) :=
  a.deg = b.1 ∧ total (prune D (dot α z t a)) ≤ cash b.2

def Report (α : Cell → R) (z t : ℝ) (D : Finset R) (V : Plan) (B : List (ℕ × ℕ)) :=
  List.Forall₂ (covered α z t D) V B

theorem clipped_ok (h : Domain s z t) (f : ℕ → ℕ) (hk : α (pt (f k)) ∈ D) (V : Plan) :
    Report α z t D (V.map (rename f)) (clipped k s V) := by
  have hk' : reindex α f (pt k) ∈ D := by rw [reindex_pt]; exact hk
  induction V with
  | nil => exact .nil
  | cons a V ih =>
    refine List.Forall₂.cons ⟨rfl,?_⟩ ih
    change total (prune D ((t:ℂ)^a.deg • amountAt α z (relist f a.rows))) ≤
      cash (grouped s a.deg (eraseRows k a.rows))
    rw [change_amount,map_smul,total_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg h.nonneg,eraseRows_value hk']
    exact regroup h _ _ _ _

theorem ordinary (h : ValidAt s α z t V) (D : Finset R) :
    Report α z t D V (prices s V) := by
  induction V with
  | nil => exact .nil
  | cons a V ih =>
    exact List.Forall₂.cons ⟨rfl,(prune_total _ _).trans (h a (by simp))⟩
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

end Bilayer.Triplet.Cluster.Stamp.Contact
