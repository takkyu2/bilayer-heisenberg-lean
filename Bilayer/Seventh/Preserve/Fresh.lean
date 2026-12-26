module

public import Bilayer.Seventh.Preserve.Layers

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Preserve
open Function Translation Diagram.Compact Weighted Overlap Slices

variable {j k m n : ℕ} {A B C D X Y Z H : Plan}

variable {F G : ℕ → Rows}

theorem early_eq (h : ∀ k ≤ j, F k = G k) : early j F = early j G := by
  apply List.map_congr_left
  intro k hk
  rw [h k (Nat.le_of_lt_succ (List.mem_range.mp hk))]

theorem early_agree (hm : j ≤ m) (hn : j ≤ n) (h : ∀ k ≤ j, F k = G k) :
    Agree j (early m F) (early n G) := by
  rw [Agree,cap_early hm,cap_early hn,early_eq h]

theorem later_agree (hm : j ≤ m) (hn : j ≤ n) (X Y : Plan) :
    Agree j (later m X) (later n Y) := by
  rw [Agree,cap_later hm,cap_later hn]

theorem Agree.split (h : Agree j A B) : Agree j (separate A) (separate B) := by
  apply h.flat (f:=splitOne)
  intro a b hb
  have aux (T : Rows) (m : b ∈ stocks a.deg T) : a.deg ≤ b.deg := by
    cases T with
    | nil => cases m
    | cons x T => rw [List.mem_singleton.mp m]; exact le_rfl
  exact (List.mem_append.mp hb).elim (aux _) (aux _)

theorem Agree.price (h : Agree j A B) : Agree j (reprice A) (reprice B) :=
  h.map fun _ => le_rfl

theorem Agree.banded (h : Agree j A B) (hm : j ≤ m) (hn : j ≤ n) :
    Agree j (bands m A) (bands n B) :=
  ((early_agree hm hn (fun _ hk => h.rows hk)).append (later_agree hm hn A B)).split

theorem Agree.adjusted (h : Agree j A B) (hm : j ≤ m) (hn : j ≤ n) :
    Agree j (fresh m A) (fresh n B) := (h.banded hm hn).price

theorem trace_agree (hm : j ≤ m) (hn : j ≤ n) (h : ∀ k ≤ j, F k = G k) (X Y : Plan) :
    Agree j (tracePlan m F X) (tracePlan n G Y) :=
  (early_agree hm hn h).split.price.append (later_agree hm hn X Y)

end Bilayer.Triplet.Cluster.Diagram.Preserve
