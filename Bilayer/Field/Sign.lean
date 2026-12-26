module

public import Bilayer.Field.Product

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Field
open Translation Response Bilayer.Order


variable {n L : ℕ} {g : ℝ} {P : Period} {u : Wave (box n g)} {v : Wave (plane n)}

attribute [-instance] XY.configFintype



def meanZ (w : Wave P) (i : Site P) : ℝ := ∑ σ, ‖w σ‖^2 * spin (σ i)

theorem reversed (w : Wave P) (i : Site P) :
    meanZ (turn w) i = -meanZ w i := by
  rw [meanZ, meanZ, ← Equiv.sum_comp (invert P) (fun σ => ‖w σ‖^2 * spin (σ i)),
    ← sum_neg_distrib]
  refine sum_congr rfl fun σ _ => ?_
  simp only [turn, show invert P σ i = !(σ i) from rfl]
  cases σ i <;> simp [spin]

theorem same_bound (w : Wave P) (r : Cells P) :
    swapCost (marshall w) (r,false) (r,true) ≤
      ∑ σ, ‖w σ‖^2 * ((1 + spin (σ (r,false)) * spin (σ (r,true))) / 2) := by
  have he : exchange P r 0 = Equiv.swap (r,false) (r,true) := by
    change Equiv.swap (r,false) (r - q P 0,true) = _
    simp
  unfold swapCost
  rw [← he]
  apply sum_le_sum
  intro σ _
  by_cases h : σ (r,false) = σ (r,true)
  · have hs : σ ∘ exchange P r 0 = σ := by rw [he]; exact funext (Equiv.apply_swap_eq_self h)
    rw [hs,self_dot,marshall_sq,h]
    cases σ (r,true) <;> norm_num [spin]
  have hs : σ ∘ exchange P r 0 ≠ σ := by
    rw [he]
    intro hh
    apply h
    simpa using (congrFun hh (r,true))
  have hz : spin (σ (r,false)) * spin (σ (r,true)) = -1 := by
    cases h₁ : σ (r,false) <;> cases h₂ : σ (r,true) <;> simp_all [spin]
  simp only [hz,marshall,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re,
    parity_exchange σ r 0 hs]
  rw [show parity σ * ‖w σ‖ * (-parity σ * ‖w (σ ∘ exchange P r 0)‖) =
    -(parity σ ^ 2 * (‖w σ‖ * ‖w (σ ∘ exchange P r 0)‖)) by ring, parity_sq]
  linarith [mul_nonneg (norm_nonneg (w σ)) (norm_nonneg (w (σ ∘ exchange P r 0)))]

end Bilayer.Field
