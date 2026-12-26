module

public import Bilayer.Triplet.Blocked

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Exact local losses in the sum of the transformed vacuum columns -/

variable {z u s b p : ℝ} {i j : R} {x : Poly R}

theorem inverse_symm (hx : x 0 = 1) (i j : R) : localInverse i j x = localInverse j i x := by
  rw [inverse_pair,inverse_pair,reverseDouble,reverseDouble,joint_symm hx i j,mul_comm]
  abel

theorem balance_inv (hz : 0 < z) (h : i ≠ j) (hi : total (single i j x) ≤ s)
    (hj : total (single j i x) ≤ s) (hp : total (joint i j x) ≤ p)
    (hb : total (joint i j x + deposit z u i j) ≤ b)
    (hfi : paint (single i j x) = single i j x) {a d : ℝ}
    (ha : total (single i j x * balance z u i j x) + a ≤ s * fall z s b)
    (hd : total (single j i x * balance z u i j x) + d ≤ s * fall z s b) :
    total (localInverse i j x * balance z u i j x) + (a + d) ≤
      expMass s p * fall z s b := by
  have ht := balance_le hz h hi hj hb hfi
  have hs := (total_nonneg _).trans hi
  have hp' := (total_nonneg _).trans hp
  have hM := (total_mul _ _).trans (mul_le_mul (double_bound hi hj hp).2 ht
    (total_nonneg _) (by positivity))
  rw [inverse_pair,add_mul,sub_mul,sub_mul,one_mul]
  refine (add_le_add ((total_add _ _).trans (add_le_add ((total_sub _ _).trans
    (add_le_add (total_sub _ _) le_rfl)) hM)) le_rfl).trans ?_
  unfold expMass
  linarith only [ht,ha,hd]

open Translation
variable {n : ℕ} {t r : ℝ}

def net (z u r b : ℝ) :=
  vacuumBill z u (3*stake z u+(r-b)) (stake z u+b) b - 3*(stake z u)^2

theorem net_bound (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hr : deviationSize z u n t ≤ r) (i : Rung n) (q : Bool) :
    let j := i + lattice n q
    let x := scaled z n t
    total (stripVac (remainder z u i j x)) + (losses z u t i j + losses z u t j i) ≤
      net z u r (common z u x) := by
  let x := scaled z n t
  let j := i + lattice n q
  let b := common z u x
  let s := 3*stake z u+(r-b)
  let p := stake z u+b
  have hx := scaled_vac z n ht
  have h : i ≠ j := site_ne i q
  obtain ⟨h₁,hi,hp⟩ := star_pieces hn hz hu ht i hr j (link_add i q)
  obtain ⟨h₂,hj,_⟩ := star_pieces hn hz hu ht j hr i (link_sub i q)
  have hL := hop_blocked hn hz hu (link_add i q) h₁ hi
  have hR := hop_blocked hn hz hu (link_sub i q) h₂ hj
  dsimp only at hL hR
  rw [inverse_symm hx j i,← pair_swap h] at hR
  have ha := balance_blocked hn hz hu ht (link_add i q) h₁ hi hj
    (link_common hz u ht (link_add i q)).le
  have hd := balance_blocked hn hz hu ht (link_sub i q) h₂ hj hi
    (link_common hz u ht (link_sub i q)).le
  rw [← balance_symm hz h hx] at hd
  have hb : total (joint i j x + deposit z u i j) ≤ b := (common_eq hz u ht i q).le
  have hB := balance_inv hz h hi hj hp hb (paint_single _ _ z ht) ha hd
  have hS := scatter_le hz h hi hj hp (paint_single _ _ z ht)
  have hC : total ((credit u:ℂ) • double i j x) ≤ credit u * (p+s^2) := by
    have hc : 0 ≤ credit u := by unfold credit; positivity
    rw [total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (double_bound hi hj hp).1 hc
  dsimp only
  rw [remainder_eq hz h hx,map_sub,map_smul,stripVac_one,smul_zero,sub_zero]
  refine (add_le_add ((total_strip _).trans ((total_sub _ _).trans
    (add_le_add ((total_add _ _).trans (add_le_add ((total_add _ _).trans
      (add_le_add ((total_add _ _).trans (add_le_add hL hR)) hS)) le_rfl)) hC))) le_rfl).trans ?_
  unfold net vacuumBill
  dsimp [p,s,b,j,x] at *
  linarith only [hB]


def slope (m : ℕ) (r b : ℝ) := 4*m*b - m*(m+1)*r/2

theorem common_mem (hn : 0 < n) (hz : 0 < z) (u : ℝ) (ht : 0 ≤ t)
    (hr : deviationSize z u n t ≤ r) : common z u (scaled z n t) ∈ Set.Icc (0:ℝ) r := by
  refine ⟨total_nonneg _,?_⟩
  have h := total_hit (0+lattice n false) (deviation z u n t 0)
  rw [link_joint hn hz u t (link_add 0 false),deviation_site hz u ht] at h
  exact h.trans hr

theorem star_loss (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hr : deviationSize z u n t ≤ r) (m : ℕ) (i : Rung n) :
    2 * credit u * slope m r (common z u (scaled z n t)) ≤
      ∑ j ∈ links i, losses z u t i j := by
  have he (j : Rung n) (hj : j ∈ links i) :
      total (hit j (deviation z u n t i)) = common z u (scaled z n t) := by
    rw [link_joint hn hz u t hj]
    exact link_common hz u ht hj
  have hb := overlap_bound m (links i) (deviation z u n t i)
  rw [sum_congr rfl he,sum_const,link_count hn,nsmul_eq_mul,deviation_site hz u ht] at hb
  have hc : 0 ≤ credit u := by unfold credit; positivity
  simp only [losses,← mul_sum]
  rw [mul_assoc,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hc
  unfold slope
  norm_num at hb
  linarith only [hb,mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (m:ℝ)*(m+1))]

end Bilayer.Triplet
