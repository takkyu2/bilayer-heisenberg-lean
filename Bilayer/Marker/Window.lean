module

public import Bilayer.Marker.Prune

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

theorem prune_transfer (hj : j ∉ D) (x : Poly R) :
    prune (D.image some) (transfer j x) = transfer j (prune D x) := by
  change prune _ (shift (some j) none _) = shift (some j) none _
  rw [prune_swap (by simp [hj]) (by simp),prune_lift]

theorem prune_leg (hi : i ∉ D) (z : ℝ) : prune (D.image some) (leg z i) = leg z i :=
  prune_cord (by simp) (by simp [hi]) z

theorem prune_symbol (hi : i ∉ D) (hj : j ∉ D) (z u : ℝ) (X Y Z F : Poly R) :
    prune (D.image some) (symbol z u i j X Y Z F) =
      symbol z u i j (prune D X) (prune D Y) (prune D Z) (prune D F) := by
  have he : prune D (1:Poly R) = 1 := prune_fix fun _ _ => clear_one _
  simp only [symbol,map_add,map_sub,prune_mul,prune_transfer hj,prune_leg hi,
    prune_leg hj,prune_lift,prune_cord hi hj,map_smul,he,prune_swap hi hj]

def invoice (z u : ℝ) (i j : R) (C : Poly R) :=
  let w := jet i j C
  symbol z u i j (single i j w) (single j i w) (joint i j w)
    (Diagram.trace z i j (double i j w))

theorem second (i j : R) (C : Poly R) : single j i (jet i j C) = away i (hit j C) := by
  rw [jet_swap,single_jet]

theorem invoice_eq (z u : ℝ) (i j : R) (C : Poly R) :
    invoice z u i j C =
      let x := away j (hit i C)
      let y := away i (hit j C)
      let w := hit j (hit i C)
      symbol z u i j x y w (Diagram.trace z i j (w+x*y)) := by
  simp only [invoice,double,single_jet,second,joint_jet]

theorem invoice_prune (hi : i ∉ D) (hj : j ∉ D) (z u : ℝ) (C : Poly R) :
    invoice z u i j (prune D C) = prune (D.image some) (invoice z u i j C) := by
  simp only [invoice_eq,prune_symbol hi hj,prune_cut hi hj,map_add,prune_mul,prune_hit,prune_away]

theorem invoice_bound (hz : 0 < z) (h : i ≠ j)
    (hTi : Filled i T) (hTj : Clear j T)
    {C : Poly R} (hi : i ∉ D) (hj : j ∉ D)
    {B : ℝ} (he : Isotropic (invoice z u i j C))
    (hm : total (prune (D.image some) (invoice z u i j C)) ≤ 6*q z * B) :
    let w := jet i j (prune D C)
    total (bill z u i j w T - pairOp z i j T - away j (pairOp z j i (single j i w * T))) ≤
      B * total T := by
  dsimp only
  rw [free_eq hz h (jet_vac ..) u hTi hTj,add_sub_right_comm,add_sub_cancel_left,
    add_sub_cancel_left]
  have he' := he.prune' (D.image some)
  rw [← invoice_prune hi hj] at he' hm
  exact control_growth hz h (single_clear _ _ _) (single_filled _ _ _) hTi hTj he' hm

end Bilayer.Triplet.Cluster.Marker
