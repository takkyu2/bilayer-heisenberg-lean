module

public import Bilayer.Exchange.Dual

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker.Exchange
open Function Diagram

variable {R : Type} [Fintype R] [DecidableEq R]
variable {x y w v x' y' : Poly R} {i j : R} {M : Finset R}
variable {a a' b b' c c' z u : ℝ}

theorem invariant_pull (e : Equiv.Perm R) (hx : Isotropic x) :
    Isotropic (pull e x) := by
  constructor
  · ext k
    obtain ⟨k,rfl⟩ := chroma.surjective k
    have ht : tint (changeKey e k) = tint k := Equiv.prod_comp e (fun i => hue (k i))
    have h := congrArg (fun w : Poly R => w (chroma (changeKey e k))) hx.1
    rw [paint_coeff,ht] at h
    rw [paint_coeff,pull_apply]
    exact h
  intro a
  ext k
  have ht : signOf a (changeKey e k) = signOf a k := Equiv.prod_comp e (fun i => flipAt a (k i))
  rw [reflect_apply,pull_apply,← ht,← reflect_apply,hx.2]

theorem invariant_mul (hx : Isotropic x) (hy : Isotropic y) : Isotropic (x*y) :=
  ⟨by rw [paint_mul,hx.1,hy.1],fun a => by rw [reflect_mul,hx.2 a,hy.2 a]⟩

theorem fork_iso (i : R) (hx : Isotropic x) (hv : Isotropic v) :
    Isotropic (fork i x v) := by
  have h₁ := invariant_mul (lift_iso hx) (show Isotropic (transfer i v) from invariant_pull _ (lift_iso hv))
  have h₂ := invariant_mul (lift_iso hv) (show Isotropic (transfer i x) from invariant_pull _ (lift_iso hx))
  exact ⟨by rw [fork,map_add,h₁.1,h₂.1],fun a => by rw [fork,map_add,h₁.2 a,h₂.2 a]⟩

theorem sym_total (hz : 0 < z) (h : i ≠ j)
    (hx : EndPiece i j x) (hv : Filled i v) (hv' : Clear j v)
    (hy : Clear i y) (hy' : Filled j y) (he : Isotropic v ∨ Isotropic y) :
    total (sym z i j x v y) ≤ (817/500)/(6*q z) * total x * total v * total y := by
  have h₁ := fork_filled hx.1 hv
  have h₂ := fork_clear h hx.2.1 hv'
  have hs : total (sink z none (some j) (fork i x v*lift y)) ≤
      1/(6*q z) * total (fork i x v) * total (lift y) := by
    rcases he with hv | hy
    · exact (match_prod hz (by simp) h₁ h₂ (fork_iso i hx.2.2 hv)
        (clear_lift _) (lift_filled hy')).1
    rw [sink_swap hz (by simp) (h₁.mul _) ((lift_filled hy').mul_right _),mul_comm (fork ..)]
    apply (match_prod hz (by simp) (lift_filled hy') (clear_lift _) (lift_iso hy) h₂ h₁).1.trans
    exact le_of_eq (by ring)
  rw [sym_eq hz h hx.1 hx.2.1 hv hv' hy hy',total_lift,total_lift] at hs
  apply hs.trans
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (fork_total hz hx.1 hv hx.2.2) (by have := q_pos hz; positivity)) (total_nonneg _)).trans_eq ?_
  ring

end Bilayer.Triplet.Cluster.Marker.Exchange
