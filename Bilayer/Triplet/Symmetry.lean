module

public import Bilayer.Triplet.Continuity

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


open Translation

variable {n : ℕ} {g t : ℝ}

/-! # Equality of the site norms by translation -/

section

variable {R : Type} [Fintype R] [DecidableEq R]

def changeKey (e : Equiv.Perm R) : Equiv.Perm (Key R) :=
  Equiv.arrowCongr e.symm (Equiv.refl Color)

omit [Fintype R] [DecidableEq R] in
theorem key_at (e : Equiv.Perm R) (k : Key R) (i : R) : changeKey e k i = k (e i) := rfl

omit [DecidableEq R] in
theorem key_disjoint (e : Equiv.Perm R) (k l : Key R) :
    Disjoint (occ (changeKey e k)) (occ (changeKey e l)) ↔ Disjoint (occ k) (occ l) := by
  simp only [Finset.disjoint_left, mem_occ, key_at]
  constructor
  · intro h i
    obtain ⟨i,rfl⟩ := e.surjective i
    exact @h i
  · exact fun h i => @h (e i)

theorem times_at (e : Equiv.Perm R) (k l m : Key R) :
    times (changeKey e k) (changeKey e l) (changeKey e m) = times k l m := by
  have h : (changeKey e k ⊔ changeKey e l) = changeKey e (k ⊔ l) := rfl
  by_cases hd : Disjoint (occ k) (occ l) <;>
    simp only [times, h, key_disjoint, hd, ↓reduceIte, ket_apply, EmbeddingLike.apply_eq_iff_eq,
      zero_apply]

def pull (e : Equiv.Perm R) : Op R where
  toFun x := ⟨fun k => x (changeKey e k)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype R] [DecidableEq R] in
theorem pull_apply (e : Equiv.Perm R) (x : Poly R) (k : Key R) :
    pull e x k = x (changeKey e k) := rfl

omit [DecidableEq R] in
@[simp] theorem pull_one (e : Equiv.Perm R) : pull e (1 : Poly R) = 1 := by
  have h (k : Key R) : changeKey e k = 0 ↔ k = 0 :=
    (changeKey e).injective.eq_iff (a := k) (b := 0)
  ext k
  simp [pull_apply,h]

@[simp] theorem pull_mul (e : Equiv.Perm R) (x y : Poly R) :
    pull e (x*y) = pull e x * pull e y := by
  ext k
  simp only [pull_apply,mul_expand,Triplet.sum_apply,smul_apply]
  symm
  refine Fintype.sum_equiv (changeKey e) _ _ fun l =>
    Fintype.sum_equiv (changeKey e) _ _ fun m => ?_
  rw [times_at]

theorem pull_hit (e : Equiv.Perm R) (i : R) (x : Poly R) :
    pull e (hit i x) = hit (e i) (pull e x) := by
  ext k
  simp only [pull_apply,hit_apply,mem_occ,key_at]

@[simp] theorem pull_pow (e : Equiv.Perm R) (x : Poly R) (m : ℕ) :
    pull e (x^m) = (pull e x)^m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pull_mul, ih, pow_succ]

theorem pull_activity (e : Equiv.Perm R) (i : R) (x : Poly R) :
    pull e (activity i x) = activity (e i) (pull e x) := by
  simp only [activity,pull_mul,pull_hit,reciprocal,map_sum,pull_pow,map_sub,pull_one]

theorem total_pull (e : Equiv.Perm R) (x : Poly R) : total (pull e x) = total x :=
  Fintype.sum_equiv (changeKey e) _ _ fun _ => rfl

def shiftBits (e : Equiv.Perm R) : Equiv.Perm (Bits R) :=
  Equiv.arrowCongr (Equiv.prodCongr e.symm (Equiv.refl Bool)) (Equiv.refl Bool)

omit [DecidableEq R] in
theorem column_shift (e : Equiv.Perm R) (k : Key R) (σ : Bits R) :
    column (changeKey e k) (shiftBits e σ) = column k σ :=
  Fintype.prod_equiv e _ _ fun _ => rfl

theorem encode_shift (e : Equiv.Perm R) (u : Amplitudes R) :
    pull e (encode u) = encode (u ∘ shiftBits e) := by
  ext k
  rw [pull_apply,encode_apply,encode_apply]
  symm
  refine Fintype.sum_equiv (shiftBits e) _ _ fun σ => ?_
  rw [column_shift]; rfl

end

theorem branch_shift (n : ℕ) (ht : 0 ≤ t) (a : Rung n) :
    pull (Equiv.addLeft a) (branch n t) = branch n t := by
  rcases ht.eq_or_lt with rfl|hp
  · simp
  let u := (exists_lowest n t).choose
  have hu : Ground (box n t⁻¹) u := (lowest_iff (inv_pos.mpr hp) _).mp
    (by rw [inv_inv]; exact (exists_lowest n t).choose_spec)
  have he : u ∘ shiftBits (Equiv.addLeft a) = u :=
    funext fun σ => box_translate (inv_pos.mpr hp).le hu a σ
  change pull _ (normalize u) = normalize u
  rw [normalize,map_smul,encode_shift,he]

def radius (x : BellVec n) := total (activity 0 x)

theorem radius_eq (ht : 0 ≤ t) (i : Rung n) :
    total (activity i (branch n t)) = radius (branch n t) := by
  unfold radius
  rw [← total_pull (Equiv.addLeft i) (activity 0 _),pull_activity,branch_shift n ht,
    show (Equiv.addLeft i) 0 = i from add_zero i]

theorem weighted_branch (n : ℕ) (ht : 0 ≤ t) :
    total (weighted (branch n t)) = Fintype.card (Rung n) * radius (branch n t) := by
  rw [total_weighted (branch_vac n ht)]
  simp only [radius_eq ht,sum_const,card_univ,nsmul_eq_mul]

theorem radius_continuous (n : ℕ) (T : ℝ) :
    ContinuousOn (fun t => radius (branch n t)) (Set.Icc 0 T) :=
  (continuous_total.comp (continuous_activity 0)).comp_continuousOn (continuous_branch n T)

@[simp] theorem radius_zero (n : ℕ) : radius (branch n 0) = 0 := by
  simp [radius,activity]

end Bilayer.Triplet
