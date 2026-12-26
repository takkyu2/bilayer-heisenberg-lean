module

public import Bilayer.Stamp.Dot
public import Bilayer.Weighted.Anchor

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Weighted.Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows}

variable {α : Cell → R} {a b : Item}

theorem readAt_sub (α : Cell → R) (z t : ℝ) (V : Plan) :
    readAt α z t (flipSign V) = -readAt α z t V := by
  induction V with
  | nil => simp [flipSign,readAt_empty]
  | cons a V ih =>
    rw [flipSign,List.map_cons,← flipSign,readAt_cons,readAt_cons,ih]
    simp [dot,amountAt_scale,add_comm]

theorem readAt_times (α : Cell → R) (z t : ℝ) (V W : Plan) :
    readAt α z t (timesPlan V W) = readAt α z t V * readAt α z t W := by
  induction V with
  | nil => simp [timesPlan,readAt_empty]
  | cons a V ih =>
    rw [timesPlan,List.flatMap_cons,← timesPlan,readAt_append,ih,readAt_cons,add_mul]
    congr 1
    clear ih
    induction W with
    | nil => simp [readAt_empty]
    | cons b W ih => rw [List.map_cons,readAt_cons,dot_times,ih,readAt_cons,mul_add]

theorem ValidAt.append (h : ValidAt s α z t V) (k : ValidAt s α z t W) :
    ValidAt s α z t (V++W) := by simpa only [ValidAt,List.forall_mem_append] using And.intro h k

theorem ValidAt.sub (h : ValidAt s α z t V) : ValidAt s α z t (flipSign V) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  simpa [dot,amountAt_scale] using h b hb

theorem ValidAt.mul (h : ValidAt s α z t V) (k : ValidAt s α z t W) :
    ValidAt s α z t (timesPlan V W) := by
  intro e he
  obtain ⟨a,ha,hmem⟩ := List.mem_flatMap.mp he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hmem
  rw [dot_times]
  exact (total_mul _ _).trans
    ((mul_le_mul (h a ha) (k b hb) (total_nonneg _) (cash_nonneg _)).trans (cash_product ..))

theorem ValidAt.bound (h : ValidAt s α z t V) :
    total (readAt α z t V) ≤ cash (sumPlan s V) := by
  induction V with
  | nil => simp [readAt_empty,sumPlan]
  | cons a V ih =>
    rw [readAt_cons,sumPlan,List.map_cons,List.sum_cons,cash_add]
    exact (total_add _ _).trans (add_le_add (h a (by simp))
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb))))
end Bilayer.Triplet.Cluster.Stamp
