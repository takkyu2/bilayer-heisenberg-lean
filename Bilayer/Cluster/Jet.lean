module

public import Bilayer.Cluster.Count

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

variable {R : Type} [Fintype R] [DecidableEq R]

/-! # An arbitrary reference cluster

Only the part of a connected polynomial meeting one of the two ends
contributes to a bond. Its creation exponential terminates at degree two. -/

variable {i j : R} {x y : Poly R}

def jet (i j : R) (C : Poly R) : Poly R :=
  (1 + hit i C) * (1 + away i (hit j C))

theorem jet_zero (i j : R) : jet i j (0 : Poly R) = 1 := by simp [jet]

theorem jet_vac (i j : R) (C : Poly R) : jet i j C 0 = 1 := by
  simp [jet,hit_apply,away_apply]

theorem jet_swap (i j : R) (C : Poly R) : jet i j C = jet j i C := by
  have h₁ := (filled_hit i C).mul_zero ((filled_hit i C).hit' j)
  have h₂ := (filled_hit j C).mul_zero ((filled_hit j C).hit' i)
  rw [jet,jet,away_eq,away_eq,hit_comm i j]
  rw [hit_comm i j] at h₂
  linear_combination h₂ - h₁

theorem jet_add (i j : R) (C Y : Poly R) :
    jet i j (C+Y) = jet i j C * jet i j Y := by
  have he (k : R) (a b : Poly R) (ha : Filled k a) (hb : Filled k b) :
      1+(a+b) = (1+a)*(1+b) := by linear_combination -(ha.mul_zero hb)
  rw [jet,jet,jet,map_add,map_add,map_add,
    he i _ _ (filled_hit _ _) (filled_hit _ _),
    he j _ _ ((filled_hit _ _).away' _) ((filled_hit _ _).away' _)]
  ring

theorem reciprocal_jet (i j : R) (C : Poly R) :
    reciprocal (jet i j C) = jet i j (-C) := by
  apply cancel_right (jet_vac i j C)
  rw [reciprocal_mul (jet_vac _ _ _),← jet_add,neg_add_cancel,jet_zero]

theorem activity_jet (i j : R) (C : Poly R) : activity i (jet i j C) = hit i C := by
  apply cancel_right (jet_vac i j C)
  rw [activity_mul (jet_vac _ _ _),jet,hit_mul,map_add,map_add,hit_away,hit_one,hit_twice,
    zero_add,zero_add,mul_zero,add_zero,← mul_assoc (hit i C),mul_add _ 1 (hit i C),mul_one,hit_annihilate,add_zero]

theorem single_jet (i j : R) (C : Poly R) : single i j (jet i j C) = away j (hit i C) := by
  rw [single,activity_jet]

theorem joint_jet (i j : R) (C : Poly R) : joint i j (jet i j C) = hit j (hit i C) := by
  rw [joint,activity_jet]

theorem jet_cumulant (i j : R) (hx : x 0 = 1) :
    jet i j (cumulant x) = localFactor i j x := by
  rw [jet,hit_cumulant hx,hit_cumulant hx]; rfl

theorem local_inverse_jet (i j : R) (hx : x 0 = 1) :
    jet i j (-cumulant x) = localInverse i j x := by
  rw [jet,map_neg,map_neg,map_neg,hit_cumulant hx,hit_cumulant hx,← sub_eq_add_neg,
    ← sub_eq_add_neg]; rfl

theorem dressed_jet {V : Op R} (h : OnPair i j V) (hx : x 0 = 1) (y : Poly R) :
    dressed V (jet i j (cumulant x)) y = dressed V x y := by
  rw [dressed_eq,reciprocal_jet,jet_cumulant _ _ hx,local_inverse_jet _ _ hx,h.localize hx]

theorem fluct_jet {V : Op R} (h : OnPair i j V) (hx : x 0 = 1) :
    fluct V (jet i j (cumulant x)) = fluct V x := by
  apply LinearMap.ext
  intro y
  rw [fluct_eq,fluct_eq,dressed_jet h hx,dressed_jet h hx]

end Bilayer.Triplet.Cluster
