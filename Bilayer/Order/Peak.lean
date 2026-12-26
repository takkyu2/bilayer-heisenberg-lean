module

public import Bilayer.Order.Moments
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation Response

variable {P : Period} {n : ℕ} {g : ℝ}

open RP (Link)


/-! # From the single staggered mode to a bulk Bragg atom -/

def peak (u : Wave (box n g)) := structureF u (0,false) / vol (box n g)

def total (σ : Config P) :=
  ∑ r : Cells P, (spin (σ (r,false)) - spin (σ (r,true)))

theorem mode_origin (σ : Config (box n g)) :
    mode (ar (0,false)) σ = total σ ∧ mode (ai (0,false)) σ = 0 := by
  have hc (r : Cells (box n g)) : charC (n:=n) 0 r = 1 := zero_charC r
  simp only [mode,Fintype.sum_prod_type]
  constructor
  · refine sum_congr rfl fun r _ => ?_
    simp [hc,ar,basis,tau,sublatticeSign,sub_eq_neg_add]
  · simp [hc,ai,basis,tau]

theorem peak_eq (u : Wave (box n g)) : peak u =
    (∑ σ, ‖u σ‖^2 * (total σ)^2) / (16 * (Fintype.card (Cells (box n g)) : ℝ)^2) := by
  rw [peak,structureF,show flipM (0,false) = ((0,false) : Mode n) from rfl]
  rw [add_self_div_two,intensity,vol_cells]
  erw [wave,wave,diagonal_mass,diagonal_mass]
  simp only [(mode_origin _).1,(mode_origin _).2,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero,sum_const_zero,add_zero,div_div]
  ring

def window (F : Finset Cell) (σ : Config P) := ∑ r ∈ F, stagger P σ r

theorem window_sum (F : Finset Cell) (σ : Config P) :
    ∑ a : Cells P, window F (σ ∘ shift a) = (F.card : ℝ) * total σ := by
  unfold window
  rw [sum_comm]
  have hs (r : Cell) : ∑ a : Cells P, stagger P (σ ∘ shift a) r = total σ :=
    Equiv.sum_comp (Equiv.addRight (q P r))
      (fun a => spin (σ (a,false)) - spin (σ (a,true)))
  simp only [hs,sum_const,nsmul_eq_mul]

theorem window_bound (hg : 0 ≤ g) {u : Wave (box n g)} (hu : Ground (box n g) u)
    (F : Finset Cell) :
    (F.card:ℝ)^2 * (∑ σ, ‖u σ‖^2 * (total σ)^2) ≤
      (Fintype.card (Cells (box n g)):ℝ)^2 * (∑ σ, ‖u σ‖^2 * (window F σ)^2) := by
  let P := box n g
  let m := (Fintype.card (Cells P):ℝ)
  have hi (a : Cells P) : (∑ σ, ‖u σ‖^2 * (window F (σ ∘ shift a))^2) =
      ∑ σ, ‖u σ‖^2 * (window F σ)^2 :=
    Fintype.sum_equiv (pre (shift a)) _ _ (fun σ => by rw [pre_apply,box_translate hg hu])
  calc
    _ ≤ ∑ σ, ‖u σ‖^2 * (m * ∑ a : Cells P, (window F (σ ∘ shift a))^2) := by
      rw [mul_sum]
      refine sum_le_sum fun σ _ => ?_
      rw [mul_left_comm,← mul_pow,← window_sum]
      exact mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun a =>
        window F (σ ∘ shift a))) (sq_nonneg _)
    _ = _ := by
      simp only [mul_left_comm (‖u _‖^2) m]
      rw [← mul_sum]
      conv_lhs => arg 2; simp only [mul_sum]
      rw [sum_comm (f:=fun σ a => ‖u σ‖^2 * (window F (σ ∘ shift a))^2)]
      simp only [hi,sum_const,card_univ,nsmul_eq_mul]
      simp only [m,P,sq,mul_assoc]

theorem peak_le_window (hg : 0 ≤ g) {u : Wave (box n g)} (hu : Ground (box n g) u)
    {F : Finset Cell} (hF : F.Nonempty) : peak u ≤ Q F (box n g) u := by
  have hf : 0 < (F.card:ℝ) := by exact_mod_cast hF.card_pos
  rw [peak_eq,Q,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := window_bound hg hu F
  unfold window at h
  linarith

theorem bragg_of_peak {b : ℝ} {ω : State} (h : Bulk g ω)
    (hp : ∀ᶠ n in atTop, ∀ u : Wave (box n g), Ground (box n g) u → b ≤ peak u) :
    b ≤ bragg ω := by
  obtain ⟨N,u,h⟩ := h
  apply le_bragg
  intro F hF
  apply ge_of_tendsto (h.moment_limit F)
  filter_upwards [h.2.1.eventually hp] with k hk
  exact (hk _ (h.1 k).ground).trans (peak_le_window (h.1 k).1 (h.1 k).ground hF)

end Bilayer.Order
