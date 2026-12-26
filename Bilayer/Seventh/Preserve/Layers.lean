module

public import Bilayer.Seventh.Preserve.Couple

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Preserve
open Function Translation Diagram.Compact Weighted Overlap Slices

variable {j k m n : ℕ} {A B C D X Y Z H : Plan}

theorem cap_early (h : j ≤ m) (F : ℕ → Rows) :
    cap j (early m F) = early j F := by
  have hx (n : ℕ) : cap j (early (j+n) F) = early j F := by
    induction n with
    | zero =>
      apply List.filter_eq_self.mpr
      intro a ha
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
      exact Nat.ble_eq.mpr (Nat.le_of_lt_succ (List.mem_range.mp hk))
    | succ n ih =>
      have e : early (j+n.succ) F = early (j+n) F ++ [item (j+n+1) (F (j+n+1))] := by
        unfold early
        rw [List.range_succ,List.map_append]
        rfl
      rw [e]
      unfold cap at *
      rw [List.filter_append,ih]
      simp [item,Nat.ble_eq]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  exact hx n

theorem cap_later (h : j ≤ m) (X : Plan) : cap j (later m X) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro a ha
  have h₁ := Nat.ble_eq.mp (List.mem_filter.mp ha).2
  simp only [Nat.ble_eq]
  omega

theorem cap_rebuild (h : j ≤ m) (X : Plan) (F : ℕ → Rows) :
    cap j (rebuild m F X) = early j F := by
  rw [rebuild,show cap j (early m F ++ later m X) = cap j (early m F) ++ cap j (later m X)
    from List.filter_append _ _,cap_early h,cap_later h,List.append_nil]

theorem cap_rows (h : k ≤ j) (A : Plan) : layerRows k (cap j A) = layerRows k A := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have he : cap j (a::A) = if Nat.ble a.deg j then a :: cap j A else cap j A :=
      List.filter_cons
    rw [he]
    split
    · unfold layerRows at *
      rw [List.flatMap_cons,List.flatMap_cons,ih]
    next ha =>
      have hn : a.deg ≠ k := by simp only [Nat.ble_eq] at ha; omega
      rw [ih]
      simp [layerRows,hn]

theorem Agree.rows (h : Agree j A B) (hk : k ≤ j) :
    layerRows k A = layerRows k B := by
  rw [← cap_rows hk A,← cap_rows hk B,show cap j A = cap j B from h]

end Bilayer.Triplet.Cluster.Diagram.Preserve
