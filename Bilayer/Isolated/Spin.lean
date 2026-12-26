module

public import Bilayer.Isolated.Basis

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Isolated
open Translation Response Bilayer.Order

variable {n L : ℕ} {P : Period}

/-! # Spin expectations in the unique ground state of a plane -/

def invert (P : Period) : Equiv.Perm (Config P) where
  toFun σ i := !(σ i)
  invFun σ i := !(σ i)
  left_inv σ := by funext i; simp
  right_inv σ := by funext i; simp

theorem invert_ground {u : Wave P} (hu : Ground P u) : Ground P (u ∘ invert P) := by
  constructor
  · unfold mass
    rw [← hu.1]
    refine @Fintype.sum_equiv _ _ ℝ ?_ ?_ _ (invert P) _ _ ?_
    intro σ; rfl
  intro v hv
  refine le_trans (le_of_eq ?_) (hu.2 v hv)
  unfold energy
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg (_ * ·) ?_
  refine @Fintype.sum_equiv _ _ ℝ ?_ ?_ _ (invert P) _ _ ?_
  intro σ; rfl

def mean (u : Wave P) (i : Site P) := ∑ σ, ‖u σ‖^2 * spin (σ i)

theorem mean_zero [Active P] {u : Wave P} (hu : Ground P u) (i : Site P) :
    mean u i = 0 := by
  obtain ⟨z,hz,h⟩ := ground_unique_phase hu (invert_ground hu)
  have hm : mean u i = -mean u i := by
    rw [mean,← sum_neg_distrib]
    refine @Fintype.sum_equiv _ _ ℝ ?_ ?_ _ (invert P) _ _ ?_
    intro σ
    have hp : u (invert P σ) = z * u σ := congrFun h σ
    have ht : spin ((invert P σ) i) = -spin (σ i) := by
      change spin (!σ i) = _
      cases σ i <;> norm_num [spin]
    rw [hp,norm_mul,hz,one_mul,ht,mul_neg,neg_neg]
  linarith

theorem rr [Active P] {u : Wave P} (hu : Ground P u)
    (i j : Site P) : avg u (R i * R j) = -avg u (X i * X j) := by
  obtain ⟨z,hz,ht⟩ := ground_unique_phase hu (turn_ground hu)
  have he : prodR (turn (R i u)) (turn (R j u)) = prodR (R i u) (R j u) := by
    simp only [prodR,turn_pair]
  rw [turn_R,turn_R,scale_both,norm_neg,Complex.norm_I,one_pow,one_mul,
    X_adj,← mul_apply_eq_comp,R_adj,← mul_apply_eq_comp] at he
  change avg (turn u) (X i * X j) = -avg u (R i * R j) at he
  rw [ht,avg_scale hz] at he
  linarith

theorem swap_eq [Active P] {u : Wave P} (hu : Ground P u)
    {i j : Site P} (hij : i ≠ j) : swapCost u i j = 1/2 + 6 * C u i j := by
  have hs := swap_avg u hij
  rw [hu.1] at hs
  unfold C
  linarith only [hs,rr hu i j,RR_TT (ground_singlet hu).1 hij]

end Bilayer.Isolated
