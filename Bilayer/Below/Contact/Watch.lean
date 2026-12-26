module

public import Bilayer.Below.Contact.Stencil
public import Bilayer.Gates.Deep.Mass
public import Bilayer.Contour.Column.Price

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp.Contact
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker

variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m k : ℕ} {s : Weighted.Units} {z t : ℝ}
variable {α β : Cell → R} {D : Finset R} {V W : Plan} {p r : ℕ}


/-! The old tickets of the centre residual record which of the six
neighbours occur in each support. Charge just those tickets that can
survive after a fixed neighbour has been discarded. -/

def alive (k : ℕ) (w : List ℕ) := if w.contains k then (0:ℕ) else 1

def surviving (k : ℕ) (x : List Gates.Report) :=
  x.map fun a => (a.1, Gates.Deep.mass (alive k) a.2)

def reserve (s : Units) (L : List ℕ) (k : ℕ) (V : Plan) :=
  surviving k (Gates.listPrice s L V)

theorem simple (hd : Domain s z t) (α : Cell → R) (d : ℕ) (T : Rows) :
    t^d * total (amountAt α z T) ≤ cash (Weighted.amount s d T) := by
  induction T with
  | nil => simp [amountAt,Weighted.amount,cash]
  | cons a T ih =>
    rw [amountAt_cons,Weighted.amount,List.map_cons,List.sum_cons,cash_add]
    refine (mul_le_mul_of_nonneg_left (total_add _ _) (pow_nonneg hd.nonneg d)).trans ?_
    rw [mul_add]
    exact add_le_add (net_charge hd _ _) ih

theorem charge (hd : Domain s z t) (hk : α (pt k) ∈ D) (L : List ℕ) (d : ℕ)
    {T : Rows} (he : Loops.valid T) :
    t^d * total (prune D (amountAt α z T)) ≤
      cash (alive k (Gates.watch L T) * Gates.basicFee s d T) := by
  unfold alive
  split
  next h =>
    have hx : k ∈ Packets.footprint T :=
      List.contains_iff_mem.mp (List.mem_filter.mp (List.contains_iff_mem.mp h)).2
    rw [Packets.removed he hx hk,total_zero,mul_zero,zero_mul,cash_zero]
  rw [one_mul]
  refine (mul_le_mul_of_nonneg_left (prune_total _ _) (pow_nonneg hd.nonneg d)).trans ?_
  unfold Gates.basicFee
  split
  · exact simple hd _ _ _
  exact Loops.fee_at α hd d he

theorem bundle (hd : Domain s z t) (hk : α (pt k) ∈ D) (L : List ℕ) (d : ℕ)
    {T : List Rows} (he : ∀ e ∈ T, Loops.valid e) :
    t^d * total (prune D (amountAt α z T.flatten)) ≤
      cash (Gates.Deep.mass (alive k) (T.map (Gates.billAt s d L))) := by
  induction T with
  | nil => simp [amountAt,cash]
  | cons a T ih =>
    rw [List.flatten_cons,amountAt_append,map_add,List.map_cons,Gates.Deep.mass_cons,cash_add]
    refine (mul_le_mul_of_nonneg_left (total_add _ _) (pow_nonneg hd.nonneg d)).trans ?_
    rw [mul_add]
    exact add_le_add (charge hd hk L d (he a List.mem_cons_self))
      (ih (fun b hb => he b (List.mem_cons_of_mem _ hb)))

theorem saved (hd : Domain s z t) (hk : α (pt k) ∈ D) (L : List ℕ) (V : Plan) :
    Report α z t D V (reserve s L k V) := by
  induction V with
  | nil => exact .nil
  | cons a V ih =>
    refine List.Forall₂.cons ⟨rfl,?_⟩ ih
    change total (prune D ((t:ℂ)^a.deg • amountAt α z a.rows)) ≤
      cash (Gates.Deep.mass (alive k) (Gates.invoice s a.deg L a.rows))
    rw [map_smul,total_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hd.nonneg,Gates.invoice,Gates.Deep.mass_collect,← Packets.amounts]
    exact bundle hd hk L a.deg (Loops.groups_valid _)

theorem turned (hd : Domain s z t) (hk : α (pt k) ∈ D) (L : List ℕ) (V : Plan)
    (h₀ : k ≠ origin) (h₁ : k ≠ right) :
    Report α z t D (rotateEnds V) (reserve s L k V) := by
  have hu : transposePoint k = k := by simp [transposePoint,h₀,h₁]
  have ha : reindex α transposePoint (pt k) ∈ D := by rw [reindex_pt,hu]; exact hk
  exact Report.move _ (saved hd ha L V)

theorem directed (hd : Domain s z t) (hk : α (pt (k+1)) ∈ D) (L : List ℕ) (V : Plan)
    (hr : k ≠ r) :
    Report α z t D (sent r V) (reserve s L k V) := by
  have ha : reindex α (labelled r) (pt k) ∈ D := by
    rw [reindex_pt]
    simpa [labelled,Ne.symm hr] using hk
  exact Report.move _ (saved hd ha L V)

end Bilayer.Triplet.Cluster.Stamp.Contact
