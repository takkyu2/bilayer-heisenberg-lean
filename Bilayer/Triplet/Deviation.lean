module

public import Bilayer.Triplet.Source

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


open Translation

variable {n : ℕ} {g t : ℝ}

variable {z u : ℝ}

/-! # The norm of deviations from the first pair -/

def deviation (z u : ℝ) (n : ℕ) (t : ℝ) (i : Rung n) :=
  activity i (scaled z n t) + hit i (source z u n)

def deviationSize (z u : ℝ) (n : ℕ) (t : ℝ) :=
  total (deviation z u n t 0)

theorem translated_scaled (z : ℝ) (ht : 0 ≤ t) (i : Rung n) :
    pull (Equiv.addLeft i) (scaled z n t) = scaled z n t := by
  have he (e : Equiv.Perm (Rung n)) (k : Key (Rung n)) :
      size (changeKey e k) = size k := by
    have hh : occ (changeKey e k) = (occ k).map e.symm.toEmbedding := by
      ext j
      simp [key_at]
    simp only [size,hh,card_map]
  have hp (e : Equiv.Perm (Rung n)) (x : BellVec n) :
      pull e (tilt z x) = tilt z (pull e x) := by
    ext k
    simp only [pull_apply,tilt_apply,he]
  rw [scaled,hp,branch_shift n ht]

theorem deviation_site (hz : 0 < z) (u : ℝ) (ht : 0 ≤ t) (i : Rung n) :
    total (deviation z u n t i) = deviationSize z u n t := by
  rw [deviationSize, deviation,deviation,← total_pull (Equiv.addLeft i) (activity 0 _ + _),
    map_add,pull_activity,pull_hit,translated_scaled z ht,source_pull hz,
    show (Equiv.addLeft i) 0 = i by simp]

theorem shifted_total {R : Type} [Fintype R] [DecidableEq R] {x : Poly R}
    (hx : x 0 = 1) (v : Poly R) :
    total (weighted x + number v) = ∑ i, total (activity i x + hit i v) := by
  rw [total]
  conv_rhs => simp only [total]; rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rcases (occ k).eq_empty_or_nonempty with hk | ⟨i,hi⟩
  · simp [(occ_empty k).mp hk,hit_apply]
  rw [add_apply,weighted_coeff hx hi,number_apply,← mul_add,norm_mul,Complex.norm_natCast]
  rw [← sum_subset (subset_univ (occ k)) (fun j _ hj => by simp [hit_apply,hj,activity_zero hj])]
  rw [sum_congr (g:=fun _ => ‖activity i x k + v k‖) rfl (fun j hj => by
    rw [add_apply,activity_eq j i hx hj hi, hit_apply,ite_eq_left hj]),sum_const,nsmul_eq_mul]
  rfl

theorem deviation_total (hz : 0 < z) (u : ℝ) (n : ℕ) (ht : 0 ≤ t) :
    total (weighted (scaled z n t) + number (source z u n)) =
      Fintype.card (Rung n) * deviationSize z u n t := by
  rw [shifted_total (scaled_vac z n ht)]
  change (∑ i, total (deviation z u n t i)) = _
  simp only [deviation_site hz u ht,sum_const,card_univ,nsmul_eq_mul]

theorem shift_joint (hz : 0 < z) (u : ℝ) (hn : 0 < n) (t : ℝ)
    (i : Rung n) (a : Bool) :
    hit (i+lattice n a) (deviation z u n t i) =
      joint i (i+lattice n a) (scaled z n t) + deposit z u i (i+lattice n a) := by
  rw [deviation,map_add,source_joint hz u hn]; rfl

theorem corrected_pieces (hz : 0 < z) (hu : 0 ≤ u) (hn : 0 < n) (ht : 0 ≤ t)
    {r : ℝ} (hR : deviationSize z u n t ≤ r) (i : Rung n) (a : Bool) :
    let x := scaled z n t
    let j := i+lattice n a
    ∃ b ∈ Set.Icc (0:ℝ) r, total (single i j x) ≤ 3*stake z u+(r-b) ∧
      total (single j i x) ≤ 3*stake z u+(r-b) ∧ total (joint i j x) ≤ stake z u + b ∧
      total (joint i j x + deposit z u i j) ≤ b := by
  let x := scaled z n t
  let j := i + lattice n a
  let b := total (joint i j x + deposit z u i j)
  have he : total (away j (deviation z u n t i)) + b ≤ r := by
    unfold b
    rw [← shift_joint hz u hn,← total_split,deviation_site hz u ht]
    exact hR
  have hh : total (away j (hit i (source z u n))) + stake z u ≤ 4 * stake z u := by
    have e := source_mass hz hu i
    rw [total_split j,source_joint hz u hn,deposit_exact hz hu] at e
    exact e
  have hs : total (single i j x) ≤ 3*stake z u+(r-b) := by
    have eq : single i j x = away j (deviation z u n t i) - away j (hit i (source z u n)) := by
      rw [deviation,map_add,add_sub_cancel_right]; rfl
    rw [eq]
    exact (total_sub _ _).trans (by linarith only [he,hh])
  have hs' : total (single j i x) = total (single i j x) := by
    have h₁ := split_total i j x
    have h₂ := split_total j i x
    rw [joint_symm (scaled_vac z n ht) j i] at h₂
    rw [scaled_radius z ht] at h₁ h₂
    exact add_right_cancel (h₂.trans h₁.symm)
  refine ⟨b,⟨total_nonneg _,by linarith only [he,total_nonneg (away j (deviation z u n t i))]⟩,
    hs,hs'.trans_le hs,?_,le_rfl⟩
  have h := total_sub (joint i j x + deposit z u i j) (deposit z u i j)
  rw [add_sub_cancel_right,deposit_exact hz hu i a,add_comm] at h
  exact h

/-- The inverse coupling before absorbing the return into the rung term. -/
def ratio (u : ℝ) := u / (1 - u*(4*credit u))

theorem denom (hu : u ∈ Set.Icc (0:ℝ) (1/2)) : 0 < 1-u*(4*credit u) := by
  unfold credit
  nlinarith [hu.1,hu.2]

theorem ratio_pos (hu : 0 < u) (hu' : u ≤ 1/2) : 0 < ratio u :=
  div_pos hu (denom ⟨hu.le,hu'⟩)

theorem ratio_product (hu : u ∈ Set.Icc (0:ℝ) (1/2)) :
    (1-u*(4*credit u)) * ratio u = u := mul_div_cancel₀ _ (denom hu).ne'

theorem effective {U : ℝ} (hg : 0 < g) (hU : 0 ≤ U)
    (h : 1 ≤ g*U + U*(4*credit U)) :
    ∃ u ∈ Set.Ioc (0:ℝ) U, ratio u = g⁻¹ ∧ 1 = u*(g+4*credit u) := by
  let f (x : ℝ) := g*x + x*(4*credit x)
  have hc : Continuous f := by unfold f credit; fun_prop
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hU hc.continuousOn
    (show 1 ∈ Set.Icc (f 0) (f U) from ⟨by simp [f], h⟩)
  unfold f at he
  have hu' : 0 < u := hu.1.lt_of_ne fun h0 => by rw [← h0] at he; norm_num at he
  refine ⟨u,⟨hu',hu.2⟩,?_,by linarith⟩
  rw [ratio, show 1 - u*(4*credit u) = g*u by linarith]
  field_simp

@[fun_prop] theorem continuous_source (z : ℝ) (n : ℕ) :
    Continuous (fun u => source z u n) := by
  unfold source deposit
  fun_prop

theorem dev_continuous (z : ℝ) (n : ℕ) {U : ℝ} (hU : U ≤ 1/2) :
    ContinuousOn (fun s => deviationSize z s n (ratio s)) (Set.Icc 0 U) := by
  have h (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) U) : 0 < 1-s*(4*credit s) :=
    denom ⟨hs.1,hs.2.trans hU⟩
  have hr : ContinuousOn ratio (Set.Icc 0 U) :=
    continuousOn_id.div (by unfold credit; fun_prop) (fun s hs => (h s hs).ne')
  have hm : Set.MapsTo ratio (Set.Icc 0 U) (Set.Icc 0 1) := by
    intro s hs
    refine ⟨div_nonneg hs.1 (h s hs).le,(div_le_iff₀ (h s hs)).mpr ?_⟩
    unfold credit
    nlinarith [hs.1,hs.2.trans hU]
  exact continuous_total.comp_continuousOn (((continuous_activity 0).comp_continuousOn
    ((scaled_continuous z n 1).comp hr hm)).add
      (((continuous_hit 0).comp (continuous_source z n)).continuousOn))

@[simp] theorem dev_zero (z : ℝ) (n : ℕ) : deviationSize z 0 n (ratio 0) = 0 := by
  simp [deviationSize,deviation,source,deposit,ratio,activity]

end Bilayer.Triplet
