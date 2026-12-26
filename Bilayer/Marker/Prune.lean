module

public import Bilayer.Marker.Free
public import Bilayer.Cluster.Prune

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function


variable {R : Type} [Fintype R] [DecidableEq R]
variable {x y : Poly R} {i j : R} {M : Finset R}

open Diagram
variable {z u : ℝ} {X Y Z F T : Poly R}

variable {D : Finset R}

/-! # Removing occupied sites before the marked calculation -/

theorem prune_mul (D : Finset R) (x y : Poly R) :
    prune D (x*y) = prune D x * prune D y := by
  induction D using Finset.induction_on with
  | empty => simp only [prune_empty]
  | insert k S _ ih => simp only [prune_insert,ih,away_mul]

theorem prune_fix (h : ∀ k ∈ D, Clear k x) : prune D x = x := by
  induction D using Finset.induction_on with
  | empty => exact prune_empty _
  | insert k S _ ih =>
    rw [prune_insert,ih (fun l hl => h l (mem_insert_of_mem hl)),
      away_eq,h k (mem_insert_self _ _),sub_zero]

theorem prune_cord (hi : i ∉ D) (hj : j ∉ D) (z : ℝ) :
    prune D (cord z i j) = cord z i j :=
  prune_fix fun _ hk => cord_clear (ne_of_mem_of_not_mem hk hi) (ne_of_mem_of_not_mem hk hj) _

theorem prune_slice (hi : i ∉ D) (a : Color) (x : Poly R) :
    prune D (slice i a x) = slice i a (prune D x) := by
  ext k
  have he : Disjoint D (occ (update k i a)) ↔ Disjoint D (occ k) := by
    rw [disjoint_left,disjoint_left]
    constructor <;> intro h b hb <;> simpa [ne_of_mem_of_not_mem hb hi] using h hb
  simp only [prune_apply,slice_apply,he]
  split_ifs <;> rfl

theorem prune_cut (hi : i ∉ D) (hj : j ∉ D) (z : ℝ) (x : Poly R) :
    prune D (Diagram.trace z i j x) = Diagram.trace z i j (prune D x) := by
  simp only [Diagram.trace,LinearMap.smul_apply,map_smul,trace_eq,map_sum,prune_slice hi,prune_slice hj]

theorem prune_swap (hi : i ∉ D) (hj : j ∉ D) (x : Poly R) :
    prune D (shift i j x) = shift i j (prune D x) := by
  ext k
  have he : Disjoint D (occ (changeKey (Equiv.swap i j) k)) ↔ Disjoint D (occ k) := by
    rw [disjoint_left,disjoint_left]
    constructor <;> intro h b hb <;> simpa [key_at,Equiv.swap_apply_of_ne_of_ne
      (ne_of_mem_of_not_mem hb hi) (ne_of_mem_of_not_mem hb hj)] using h hb
  simp only [shift,pull_apply,prune_apply,he]

theorem prune_lift (D : Finset R) (x : Poly R) :
    prune (D.image some) (lift x) = lift (prune D x) := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert k S _ ih =>
    rw [image_insert,prune_insert,prune_insert,ih,away_eq,away_eq,map_sub,lift_hit]

end Bilayer.Triplet.Cluster.Marker
