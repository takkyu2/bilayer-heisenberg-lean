module

public import Bilayer.Cluster.Sizes

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Omit external sites which the input already occupies -/

def prune (D : Finset R) : Op R where
  toFun x := ⟨fun k => if Disjoint D (occ k) then x k else 0⟩
  map_add' x y := by ext k; by_cases h : Disjoint D (occ k) <;> simp [h]
  map_smul' a x := by ext k; by_cases h : Disjoint D (occ k) <;> simp [h]

variable {z u : ℝ} {i j k : R} {x y : Poly R} {D : Finset R}

theorem prune_apply (D : Finset R) (x : Poly R) (k : Key R) :
    prune D x k = if Disjoint D (occ k) then x k else 0 := rfl

@[simp] theorem prune_empty (x : Poly R) : prune ∅ x = x := by
  ext k; simp [prune_apply]

theorem prune_insert (k : R) (D : Finset R) (x : Poly R) :
    prune (insert k D) x = away k (prune D x) := by
  ext l
  simp only [prune_apply,away_apply,disjoint_insert_left]
  split_ifs <;> tauto

theorem prune_hit (D : Finset R) (k : R) (x : Poly R) :
    prune D (hit k x) = hit k (prune D x) := by
  ext l; simp only [prune_apply,hit_apply]; split_ifs <;> rfl

theorem prune_away (D : Finset R) (k : R) (x : Poly R) :
    prune D (away k x) = away k (prune D x) := by rw [away_eq,map_sub,prune_hit,away_eq]

theorem prune_total (D : Finset R) (x : Poly R) : total (prune D x) ≤ total x := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert k D hk ih => rw [prune_insert]; exact (total_away _ _).trans ih

theorem prune_vanish (hk : k ∈ D) (hx : Filled k x) : prune D x = 0 := by
  rw [← insert_erase hk,prune_insert,away_eq,← prune_hit,hx,sub_self]

theorem prune_deposit (hz : 0 < z) (h : i ≠ j) (hi : i ∉ D) (hj : j ∉ D) (u : ℝ) :
    prune D (deposit z u i j) = deposit z u i j := by
  have hx : Lies {i,j} (deposit z u i j) := by
    rw [deposit,seed_metric hz h]; exact ((lies_metric _ _).smul _).smul _
  ext k
  by_cases hk : deposit z u i j k = 0
  · simp [prune_apply,hk]
  simp [prune_apply,hx k hk,hi,hj]

theorem Isotropic.prune' (hx : Isotropic x) (D : Finset R) : Isotropic (prune D x) := by
  constructor
  · ext k
    obtain ⟨k,rfl⟩ := chroma.surjective k
    have he := paint_coeff x k
    rw [hx.1] at he
    simp only [paint_coeff,prune_apply,he,occ_chroma,mul_ite,mul_zero]
  intro a
  have he : reflect a (prune D x) = prune D (reflect a x) := by
    ext k; simp only [prune_apply,reflect_apply,mul_ite,mul_zero]
  rw [he,hx.2 a]

theorem Isotropic.single' (hx : Isotropic x) (i j : R) : Isotropic (away j (hit i x)) := by
  refine ⟨?_,fun a => ?_⟩
  · simp only [away_eq,map_sub,paint_hit,hx.1]
  simp only [away_eq,map_sub,reflect_hit,hx.2 a]

theorem away_jet (i j k : R) (C : Poly R) : away k (jet i j C) = jet i j (away k C) := by
  have e (a : R) (x : Poly R) : away k (away a x) = away a (away k x) := by
    rw [away_eq a,map_sub,← hit_away_comm,away_eq a]
  rw [jet,jet,away_mul,map_add,map_add,away_one,e,← hit_away_comm,← hit_away_comm]

theorem bill_away (hz : 0 < z) (h : i ≠ j) (hi : k ≠ i) (hj : k ≠ j) (hy : Filled k y)
    (u : ℝ) (C : Poly R) :
    bill z u i j (jet i j C) y = bill z u i j (jet i j (away k C)) y := by
  have hw (X : Poly R) : away k (X*y) = 0 := by rw [away_eq,(hy.mul_right X),sub_self]
  have hF : Filled k (pairOp z i j (jet i j C * y)) := by
    have he := pair_away hz h hi hj (jet i j C * y)
    rw [hw,map_zero,away_eq,sub_eq_zero] at he
    exact he.symm
  have he (x : Poly R) (v : Poly R) (hv : Filled k v) : x*v = away k x * v := by
    rw [away_eq,sub_mul,(filled_hit k x).mul_zero hv,sub_zero]
  rw [bill_eq,bill_eq,fluct_eq,fluct_eq,dressed_one,dressed_one,dressed_eq,dressed_eq,
    reciprocal_jet,reciprocal_jet,← map_neg,← away_jet,← away_jet,
    ← he _ _ hy,← he _ _ hF,he (jet i j (-C) * _) y hy,away_mul,pair_away hz h hi hj]

theorem bill_prune (hz : 0 < z) (h : i ≠ j) (hi : i ∉ D) (hj : j ∉ D)
    (hy : ∀ k ∈ D, Filled k y) (u : ℝ) (C : Poly R) :
    bill z u i j (jet i j C) y = bill z u i j (jet i j (prune D C)) y := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert k D hk ih =>
    simp only [mem_insert,not_or] at hi hj
    rw [ih hi.2 hj.2 (fun l hl => hy l (mem_insert_of_mem hl)),prune_insert]
    exact bill_away hz h (Ne.symm hi.1) (Ne.symm hj.1) (hy k (mem_insert_self _ _)) _ _

end Bilayer.Triplet.Cluster
