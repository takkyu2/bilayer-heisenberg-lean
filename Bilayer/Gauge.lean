module

public import Bilayer.Weighted
public import Bilayer.Folding

@[expose] public section
noncomputable section

/- Adapted for weighted bilayers from HoneycombLean/Zigzag/Physical.lean (Apache-2.0). -/


open Classical Filter Topology
open scoped ComplexConjugate

namespace Bilayer

namespace Zigzag

open Translation Finset

variable {P : Period}

def diagonal (i j : Site P) (σ : Config P) : ℝ := sign i σ * sign j σ

def xxzEdge (η : ℝ) (u : Wave P) (i j : Site P) : ℝ :=
  (∑ σ, (diagonal i j σ * ‖u σ‖ ^ 2 +
    (η - diagonal i j σ) * (conj (u σ) * u (bit j (bit i σ))).re)) / 4

def fieldMean (u : Wave P) (i : Site P) : ℝ := (∑ σ, sign i σ * ‖u σ‖ ^ 2) / 2

def rawCost (η : ℝ) (u : Wave P) (i j : Site P) (d : ℝ) : ℝ :=
  xxzEdge η u i j - d * (fieldMean u i + fieldMean u j) + d ^ 2 / 2 * mass u

theorem swap_different (i j : Site P) (σ : Config P) (hs : σ i ≠ σ j) :
    σ ∘ Equiv.swap i j = bit j (bit i σ) := by
  have h : i ≠ j := fun he => hs (congrArg _ he)
  funext z
  by_cases hi : z = i
  · rw [hi]
    simp [bit, h]
    revert hs
    cases σ i <;> cases σ j <;> simp
  by_cases hj : z = j
  · rw [hj]
    simp [bit, h.symm]
    revert hs
    cases σ i <;> cases σ j <;> simp
  simp [Equiv.swap_apply_of_ne_of_ne hi hj, bit, hi, hj]

theorem exchange_term (η : ℝ) (u : Wave P) (i j : Site P) (σ : Config P) :
    diagonal i j σ * ‖u σ‖ ^ 2 +
      (η - diagonal i j σ) * (conj (u σ) * u (bit j (bit i σ))).re =
    2 * (conj (u σ) * u (σ ∘ Equiv.swap i j)).re - ‖u σ‖ ^ 2 +
      (η - 1) * (conj (u σ) * u (bit j (bit i σ))).re := by
  by_cases hs : σ i = σ j
  · have he : σ ∘ Equiv.swap i j = σ := funext (Equiv.apply_swap_eq_self hs)
    have hz : diagonal i j σ = 1 := by
      simp only [diagonal, sign, hs]; cases σ j <;> norm_num
    rw [hz, he, self_dot]
    ring
  · have hz : diagonal i j σ = -1 := by
      unfold diagonal sign
      revert hs; cases σ i <;> cases σ j <;> norm_num
    rw [hz, swap_different i j σ hs]
    ring

end Zigzag
end Bilayer

/- Adapted for weighted bilayers from HoneycombLean/Zigzag/Modulus.lean (Apache-2.0). -/


open Classical Filter Topology
open scoped ComplexConjugate

namespace Bilayer

namespace Zigzag

open Finset

variable {P : Period}

def reverseB (P : Period) : Equiv.Perm (Config P) where
  toFun σ i := if i.2 then !σ i else σ i
  invFun σ i := if i.2 then !σ i else σ i
  left_inv σ := by funext i; cases h : i.2 <;> simp [h]
  right_inv σ := by funext i; cases h : i.2 <;> simp [h]

def modulus (u : Wave P) : Vector (Site P) := fun σ => ‖u (reverseB P σ)‖

theorem reverse_bit (i : Site P) (σ : Config P) :
    bit i (reverseB P σ) = reverseB P (bit i σ) := by
  funext j
  by_cases h : j = i <;> cases he : j.2 <;> simp [reverseB, bit, h] at he ⊢ <;> simp [he]

theorem reverse_sign_A (r : Cells P) (σ : Config P) :
    sign (r,false) (reverseB P σ) = sign (r,false) σ := rfl

theorem reverse_sign_B (r : Cells P) (σ : Config P) :
    sign (r,true) (reverseB P σ) = -sign (r,true) σ := by
  simp only [sign, reverseB, Equiv.coe_fn_mk]
  cases σ (r,true) <;> norm_num

theorem reverse_diag (r s : Cells P) (σ : Config P) :
    diagonal (r,false) (s,true) (reverseB P σ) = -diagonal (r,false) (s,true) σ := by
  rw [diagonal, reverse_sign_A, reverse_sign_B, mul_neg]; rfl

theorem modulus_norm (u : Wave P) : normSq (modulus u) = mass u :=
  Equiv.sum_comp (reverseB P) (fun σ => ‖u σ‖ ^ 2)

theorem modulus_field (u : Wave P) (r s : Cells P) :
    fieldMean u (r,false) + fieldMean u (s,true) =
      z (modulus u) (r,false) - z (modulus u) (s,true) := by
  unfold fieldMean z bilinear
  rw [← Equiv.sum_comp (reverseB P) (fun σ => sign (r,false) σ * ‖u σ‖ ^ 2),
    ← Equiv.sum_comp (reverseB P) (fun σ => sign (s,true) σ * ‖u σ‖ ^ 2)]
  simp only [reverse_sign_A, reverse_sign_B, neg_mul, sum_neg_distrib, modulus,
    id_eq, sq, mul_assoc, neg_div, sub_eq_add_neg]

theorem xxzEdge_reverse (η : ℝ) (u : Wave P) (r s : Cells P) :
    xxzEdge η u (r,false) (s,true) =
      (∑ σ, (-diagonal (r,false) (s,true) σ * ‖u (reverseB P σ)‖ ^ 2 +
        (η + diagonal (r,false) (s,true) σ) * (conj (u (reverseB P σ)) *
          u (reverseB P (bit (s,true) (bit (r,false) σ)))).re)) / 4 := by
  rw [xxzEdge]
  congr 1
  symm
  apply Fintype.sum_equiv (reverseB P)
  intro σ
  rw [reverse_diag, sub_neg_eq_add, reverse_bit, reverse_bit]

theorem spinPair_sum (η : ℝ) (v : Vector (Site P)) (i j : Site P) :
    spinPair η v i j =
      (∑ σ, (-diagonal i j σ * v σ ^ 2 +
        (-(1 + η * diagonal i j σ)) * (v σ * v (bit j (bit i σ))))) / 4 := by
  simp only [spinPair, bilinear, Finset.mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro σ _
  simp only [diagonal, id_eq, Function.comp_apply]
  ring

theorem sign_abs {ι : Type} (i : ι) (σ : Bits ι) : |sign i σ| = 1 := by
  unfold sign
  split <;> norm_num

theorem diag_abs (i j : Site P) (σ : Config P) : |diagonal i j σ| = 1 := by
  simp [diagonal, abs_mul, sign_abs]

theorem phase_estimate {η : ℝ} (hη : η ∈ Set.Icc (0:ℝ) 1) {a : ℝ} (ha : |a| = 1)
    (x y : ℂ) :
    -(1 + η*a) * (‖x‖ * ‖y‖) ≤ (η+a) * (conj x * y).re := by
  have hh := Complex.abs_re_le_norm (conj x * y)
  rw [norm_mul, RCLike.norm_conj] at hh
  rcases eq_or_eq_neg_of_abs_eq ha with h | h
  · rw [h, mul_one, add_comm η, neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (abs_le.mp hh).1 (by linarith [hη.1])
  · rw [h]
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hh).2 (sub_nonneg.mpr hη.2)]

theorem modulus_edge {η : ℝ} (hη : η ∈ Set.Icc (0:ℝ) 1) (u : Wave P) (r s : Cells P) :
    spinPair η (modulus u) (r,false) (s,true) ≤ xxzEdge η u (r,false) (s,true) := by
  rw [spinPair_sum, xxzEdge_reverse]
  refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (by norm_num)
  exact add_le_add le_rfl (phase_estimate hη (diag_abs _ _ _) _ _)

theorem modulus_cost {η : ℝ} (hη : η ∈ Set.Icc (0:ℝ) 1) (u : Wave P) (r s : Cells P)
    (d : ℝ) :
    cost η 0 (modulus u) (r,false) (s,true) d ≤ rawCost η u (r,false) (s,true) d := by
  rw [cost, rawCost, modulus_norm, modulus_field, zero_mul, add_zero]
  exact add_le_add (sub_le_sub (modulus_edge hη u r s) le_rfl) le_rfl

end Zigzag

end Bilayer

/- Adapted for weighted bilayers from HoneycombLean/Zigzag/Gauge.lean (Apache-2.0). -/


open Classical Filter Topology
open scoped ComplexConjugate

namespace Bilayer

namespace Zigzag

open Finset

variable {P : Period}

def phase (σ : Config P) : ℂ := ∏ i, if σ i then Complex.I else 1

theorem phase_unit (σ : Config P) : ‖phase σ‖ = 1 := by
  rw [phase, norm_prod]
  apply prod_eq_one
  intro i _
  split <;> simp

theorem phase_bit (i : Site P) (σ : Config P) :
    phase (bit i σ) = (-Complex.I * sign i σ) * phase σ := by
  let w := fun (τ : Config P) (j : Site P) => if τ j then Complex.I else 1
  have he : ∏ j ∈ univ.erase i, w (bit i σ) j = ∏ j ∈ univ.erase i, w σ j := by
    apply prod_congr rfl
    intro j hj
    simp [w, bit, (mem_erase.mp hj).1]
  have hi : w (bit i σ) i = (-Complex.I * sign i σ) * w σ i := by
    simp only [w, bit, ite_true, sign]
    cases σ i <;> simp [neg_mul, Complex.I_mul_I]
  change (∏ j, w (bit i σ) j) = _ * ∏ j, w σ j
  rw [← mul_prod_erase univ (w (bit i σ)) (mem_univ i),
      ← mul_prod_erase univ (w σ) (mem_univ i), he, hi, mul_assoc]

theorem phase_pair (i j : Site P) (h : i ≠ j) (σ : Config P) :
    phase (bit j (bit i σ)) = -↑(diagonal i j σ) * phase σ := by
  have hj : sign j (bit i σ) = sign j σ := by simp [sign, bit, h.symm]
  rw [phase_bit, phase_bit, hj, diagonal, Complex.ofReal_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

def realize (v : Vector (Site P)) : Wave P :=
  fun σ => phase ((reverseB P).symm σ) * v ((reverseB P).symm σ)

theorem realize_apply (v : Vector (Site P)) (σ : Config P) :
    realize v (reverseB P σ) = phase σ * v σ := by simp [realize]

theorem realize_norm (v : Vector (Site P)) (σ : Config P) :
    ‖realize v (reverseB P σ)‖ ^ 2 = v σ ^ 2 := by
  rw [realize_apply, norm_mul, phase_unit, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem realize_mass (v : Vector (Site P)) : mass (realize v) = normSq v := by
  rw [mass, ← Equiv.sum_comp (reverseB P) (fun σ => ‖realize v σ‖ ^ 2)]
  simp only [realize_norm, normSq]

theorem realize_pair (v : Vector (Site P)) (i j : Site P) (h : i ≠ j) (σ : Config P) :
    (conj (realize v (reverseB P σ)) *
      realize v (reverseB P (bit j (bit i σ)))).re =
    -diagonal i j σ * (v σ * v (bit j (bit i σ))) := by
  rw [realize_apply, realize_apply, phase_pair i j h, map_mul, Complex.conj_ofReal]
  have hm : conj (phase σ) * phase σ = 1 := by
    rw [Complex.conj_mul', phase_unit]; norm_num
  rw [show conj (phase σ) * (v σ : ℂ) * (-↑(diagonal i j σ) * phase σ *
      (v (bit j (bit i σ)) : ℂ)) =
    conj (phase σ) * phase σ *
      ↑(-diagonal i j σ * (v σ * v (bit j (bit i σ)))) by push_cast; ring, hm, one_mul,
      Complex.ofReal_re]

theorem realize_edge (η : ℝ) (v : Vector (Site P)) (r s : Cells P) :
    xxzEdge η (realize v) (r,false) (s,true) = spinPair η v (r,false) (s,true) := by
  rw [xxzEdge_reverse, spinPair_sum]
  congr 1
  apply sum_congr rfl
  intro σ _
  rw [realize_norm, realize_pair _ _ _ (by simp)]
  have ha := congrArg (fun x : ℝ => x^2) (diag_abs (r,false) (s,true) σ)
  simp only [sq_abs, one_pow] at ha
  rw [← mul_assoc (η + _), show (η + diagonal (r,false) (s,true) σ) *
      -diagonal (r,false) (s,true) σ = -(1 + η * diagonal (r,false) (s,true) σ) by nlinarith]

end Zigzag
end Bilayer
