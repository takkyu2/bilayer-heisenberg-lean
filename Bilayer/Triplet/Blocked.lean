module

public import Bilayer.Triplet.Neighbors
public import Bilayer.Triplet.Incidence

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


open Translation

variable {n : ℕ} {g t : ℝ}

variable {z u : ℝ}

/-! # Bounds for products with an occupied neighbor -/

variable {r s b : ℝ} {i j : Rung n}

theorem blocked (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hj : j ∈ links i)
    (hD : total (away j (deviation z u n t i)) ≤ r)
    (y : BellVec n) (F : Rung n → ℝ)
    (hy : total y ≤ s) (hf : ∀ k ∈ (links i).erase j, total (away k y) + F k ≤ s) :
    total (single i j (scaled z n t) * y) +
        stake z u * (∑ k ∈ (links i).erase j, F k) ≤ (3*stake z u+r)*s := by
  have hp : 0 ≤ stake z u := by unfold stake; positivity
  have hk (k : Rung n) (hm : k ∈ (links i).erase j) :
      total (deposit z u i k * y) + stake z u * F k ≤ stake z u * s := by
    have h := link_ne (mem_erase.mp hm).2
    have hh : Filled k (deposit z u i k) := by
      rw [Filled,deposit,map_smul,(seed_bounds hz h).2.1]
    rw [filled_omit hh]
    exact (add_le_add (total_mul _ _) le_rfl).trans <|
      (add_le_add (mul_le_mul_of_nonneg_right (deposit_le hz hu h) (total_nonneg _))
        le_rfl).trans (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hf k hm) hp)
  have hsum := sum_le_sum hk
  rw [sum_add_distrib,← mul_sum,sum_const,card_erase_of_mem hj,link_count hn,nsmul_eq_mul] at hsum
  norm_num at hsum
  have h₁ := (total_mul _ y).trans (mul_le_mul hD hy (total_nonneg _) ((total_nonneg _).trans hD))
  rw [link_single hn hz u t hj,sub_mul,sum_mul]
  refine (add_le_add ((total_sub _ _).trans (add_le_add h₁ (total_sum _ _))) le_rfl).trans ?_
  linarith only [hsum]

def losses (z u t : ℝ) (i j : Rung n) :=
  credit u * overlap (links i) (deviation z u n t i) j

theorem balance_blocked (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hj : j ∈ links i) (hd : total (away j (deviation z u n t i)) ≤ r)
    (hi : total (single i j (scaled z n t)) ≤ s)
    (hi' : total (single j i (scaled z n t)) ≤ s)
    (hb : jointSize z u (scaled z n t) i j ≤ b) :
    total (single i j (scaled z n t) * balance z u i j (scaled z n t)) + losses z u t i j ≤
      (3*stake z u + r) * fall z s b := by
  let F (k : Rung n) := 1/(2*z^2) * total (hit k (hit j (deviation z u n t i)))
  have hh (k : Rung n) (hk : k ∈ (links i).erase j) :
      total (away k (balance z u i j (scaled z n t))) + F k ≤ fall z s b := by
    unfold F
    rw [link_joint hn hz u t hj]
    exact balance_away hz (link_ne hj) (link_ne (mem_erase.mp hk).2).symm
      (mem_erase.mp hk).1 hi hi' hb (paint_single _ _ z ht)
  have he := blocked hn hz hu hj hd _ F
    (balance_le hz (link_ne hj) hi hi' hb (paint_single _ _ z ht)) hh
  unfold F at he
  rw [← mul_sum,← mul_assoc,show stake z u * (1/(2*z^2)) = credit u by
    unfold stake credit; field_simp; ring] at he
  exact he


theorem single_away (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hj : j ∈ links i)
    (hD : total (away j (deviation z u n t i)) ≤ r)
    {k : Rung n} (hk : k ∈ (links i).erase j) :
    total (away k (single i j (scaled z n t))) ≤ 2*stake z u+r := by
  rw [link_single hn hz u t hj,← add_sum_erase _ _ hk,map_sub,map_add]
  have h : Filled k (deposit z u i k) := by
    rw [Filled,deposit,map_smul,(seed_bounds hz (link_ne (mem_erase.mp hk).2)).2.1]
  rw [away_eq k (deposit ..),h,sub_self,zero_add]
  refine (total_sub _ _).trans ?_
  rw [add_comm _ r]
  refine add_le_add ((total_away _ _).trans hD) ((total_away _ _).trans
    ((total_sum _ _).trans ?_))
  refine (sum_le_sum (fun m hm => deposit_le hz hu
    (link_ne (mem_erase.mp (mem_erase.mp hm).2).2))).trans_eq ?_
  rw [sum_const,card_erase_of_mem hk,card_erase_of_mem hj,link_count hn]; norm_num

theorem hop_blocked (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hj : j ∈ links i)
    (hD : total (away j (deviation z u n t i)) ≤ r)
    (hi : total (single i j (scaled z n t)) ≤ 3*stake z u + r) :
    let x := scaled z n t
    let s := 3*stake z u + r
    total (localInverse i j x * pairOp z i j (single i j x)) ≤
      (1+s) * (s/2) - 3*(stake z u)^2/2 := by
  let x := scaled z n t
  have h := link_ne hj
  obtain ⟨_,hf,ht⟩ := pair_singleL hz h (single_filled i j x) (single_clear i j x)
  have he (k : Rung n) (hk : k ∈ (links i).erase j) :
      total (away k (pairOp z i j (single i j x))) + stake z u/2 ≤ 1/2 * (3*stake z u+r) := by
    rw [pair_away hz h (link_ne (mem_erase.mp hk).2).symm (mem_erase.mp hk).1]
    have hl := (pair_singleL hz h ((single_filled i j x).away' k)
      ((single_clear i j x).away' k)).2.2
    linarith only [hl,single_away hn hz hu hj hD hk]
  have hy := ht.trans (mul_le_mul_of_nonneg_left hi (by norm_num))
  have hc := blocked hn hz hu hj hD _ (fun _ => stake z u/2) hy he
  rw [sum_const,card_erase_of_mem hj,link_count hn,nsmul_eq_mul] at hc
  norm_num at hc
  dsimp only
  rw [inverse_right hf]
  refine (total_sub _ _).trans ?_
  linarith only [hc,hy]

end Bilayer.Triplet
