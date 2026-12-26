module

public import Bilayer.Below.Contact.Clip

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp.Contact
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker

variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m k : ℕ} {s : Weighted.Units} {z t : ℝ}
variable {α β : Cell → R} {D : Finset R} {V W : Plan} {p r : ℕ}


variable {a b : Item} {A B : List (ℕ × ℕ)} {u v : ℕ × ℕ}

theorem covered.mul (ha : covered α z t D a u) (hb : covered α z t D b v) :
    covered α z t D (timesItem a b) (blendPrice u v) := by
  refine ⟨by simp only [timesItem,blendPrice,ha.1,hb.1],?_⟩
  rw [dot_times,prune_mul]
  exact (total_mul _ _).trans
    ((mul_le_mul ha.2 hb.2 (total_nonneg _) (cash_nonneg _)).trans (cash_product ..))

theorem Report.append (h : Report α z t D V A) (k : Report α z t D W B) :
    Report α z t D (V++W) (A++B) := by
  unfold Report at *
  induction h with
  | nil => exact k
  | cons a _ ih => exact .cons a ih

theorem Report.row (h : covered α z t D a u) (k : Report α z t D W B) :
    Report α z t D (W.map (timesItem a)) (B.map (blendPrice u)) := by
  unfold Report at *
  induction k with
  | nil => exact .nil
  | cons b _ ih => exact .cons (h.mul b) ih

theorem Report.mul (h : Report α z t D V A) (k : Report α z t D W B) :
    Report α z t D (timesPlan V W) (multiplyPrices A B) := by
  unfold Report at h
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact (Report.row a k).append ih

theorem Report.sub (h : Report α z t D V A) :
    Report α z t D (flipSign V) A := by
  unfold Report at *
  induction h with
  | nil => exact .nil
  | cons a _ ih =>
    refine .cons ⟨a.1,?_⟩ ih
    simpa [dot,amountAt_scale] using a.2

theorem Report.bound (h : Report α z t D V A) :
    total (prune D (readAt α z t V)) ≤ cash (A.map Prod.snd).sum := by
  unfold Report at h
  induction h with
  | nil => simp only [readAt_empty,map_zero,total_zero,List.map_nil,List.sum_nil,cash_zero,le_refl]
  | cons a _ ih =>
    rw [readAt_cons,map_add,List.map_cons,List.sum_cons,cash_add]
    exact (total_add _ _).trans (add_le_add a.2 ih)

def tail (m : ℕ) (A : List (ℕ × ℕ)) := A.filter fun e => Nat.ble (m+1) e.1

theorem Report.tail_bound (h : Report α z t D V A) (m : ℕ) :
    total (prune D (readAt α z t (later m V))) ≤ cash ((tail m A).map Prod.snd).sum := by
  apply Report.bound
  unfold Report at *
  induction h with
  | nil => exact .nil
  | @cons a b V A c _ ih =>
    change List.Forall₂ _ ((a::V).filter fun x => Nat.ble (m+1) x.deg)
      ((b::A).filter fun y => Nat.ble (m+1) y.1)
    rw [List.filter_cons,List.filter_cons,c.1]
    split
    · exact .cons c ih
    exact ih

theorem Report.move (f : ℕ → ℕ) (h : Report (reindex α f) z t D V A) :
    Report α z t D (V.map (rename f)) A := by
  unfold Report at *
  induction h with
  | nil => exact .nil
  | cons a _ ih =>
    refine .cons ⟨a.1,?_⟩ ih
    simpa only [rename,dot,change_amount] using a.2

theorem Report.inject (h : Report (reindex α Nat.succ) z t D V A) :
    Report α z t D (Stamp.inject V) A := Report.move _ h

theorem Report.base (h : Domain s z t) (hk : α (pt k) ∈ D) (V : Plan) :
    Report α z t D V (clipped k s V) := by
  induction V with
  | nil => exact .nil
  | cons a V ih =>
    refine List.Forall₂.cons ⟨rfl,?_⟩ ih
    change total (prune D ((t:ℂ)^a.deg • amountAt α z a.rows)) ≤
      cash (grouped s a.deg (eraseRows k a.rows))
    rw [map_smul,total_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg h.nonneg,eraseRows_value hk]
    exact regroup h _ _ _ _

theorem Report.turn (h : Domain s z t) (hk : α (pt k) ∈ D) (V : Plan)
    (h₀ : k ≠ origin) (h₁ : k ≠ right) :
    Report α z t D (rotateEnds V) (clipped k s V) := by
  have hu : transposePoint k = k := by simp [transposePoint,h₀,h₁]
  exact clipped_ok h transposePoint (by rw [hu]; exact hk) V

end Bilayer.Triplet.Cluster.Stamp.Contact
