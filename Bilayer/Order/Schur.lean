module

public import Bilayer.Order.Pair

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order.Angular
open Translation Response

variable {P : Period}

/-! # The scalar polynomial controlling the singlet–triplet mixing

B = C²+C, so B+c is strictly positive for c>1/4. The polynomial
(B-j)(B+c)−e²B is the sum of (B-2)(B-6), a nonnegative multiple of
6-B, and its value at 6. This avoids any spectral assumption. -/

def Fits (d e v j : ℝ) : Prop :=
  let c := v-j-d
  4 ≤ d ∧ 3*d-6 ≤ v-j ∧ 0 ≤ e^2+j-c-8 ∧ 0 ≤ (6-j)*(6+c)-6*e^2

def shift (b : Fin 4 → Site P) (c : ℝ) : EndR P :=
  cas b + c • (1 : EndR P)

theorem shift_eq (b : Fin 4 → Site P) (c : ℝ) (w : Wave P) :
    shift b c w = cas b w + c • w := rfl

def det (b : Fin 4 → Site P) (c j e : ℝ) : EndR P :=
  (shift b (-j)) * (shift b c) - e^2 • cas b

theorem det_eq (b : Fin 4 → Site P) (c j e : ℝ) (w : Wave P) :
    det b c j e w = cas b (shift b c w) - j • shift b c w - e^2 • cas b w := by
  change shift b (-j) (shift b c w) - e^2 • cas b w = _
  rw [shift_eq b (-j),neg_smul,sub_eq_add_neg _ (_ • shift b c w)]

variable {a r : Site P} {b : Fin 4 → Site P} {c d e v j : ℝ}

theorem shift_form (ha : ∀ i, a ≠ b i) (hb : Function.Injective b) (c : ℝ)
    (w y : Wave P) :
    prodR (shift b c w) y = prodR (center a b w + (1/2:ℝ) • w)
      (center a b y + (1/2:ℝ) • y) + (c-1/4)*prodR w y := by
  rw [shift_eq,cas_center ha hb]
  simp only [add_left,add_right,scaleL,scaleR,
    center_adj a b (center a b w) y, center_adj a b w y]
  ring

theorem shift_inj (ha : ∀ i, a ≠ b i) (hb : Function.Injective b) (hc : 1/4 < c) :
    Function.Injective (shift b c) := by
  intro u v he
  apply sub_eq_zero.mp
  let w := u - v
  have hw : shift b c w = 0 := by rw [show w = u-v from rfl,map_sub,he,sub_self]
  change w = 0
  have hh := shift_form ha hb c w w
  rw [hw,zero_prodR] at hh
  apply zero_of_quad
  apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr hc)
  linarith only [hh,prodR_nn (center a b w + (1/2:ℝ) • w)]

theorem shift_preimage (ha : ∀ i, a ≠ b i) (hr : ∀ i, r ≠ b i)
    (hb : Function.Injective b) (hc : 1/4 < c) (w : Wave P) :
    ∃ y, sep a r y = y ∧ shift b c y = sep a r w := by
  have hi := shift_inj ha hb hc
  have hs := LinearMap.surjective_of_injective hi
  obtain ⟨y,hy⟩ := hs (sep a r w)
  refine ⟨y,hi ?_,hy⟩
  conv_lhs => rw [shift_eq, ← sep_cas ha hr, ← map_smul,← map_add,← shift_eq,hy,sep_sq]
  exact hy.symm

theorem det_nonneg (hb : Function.Injective b) (h : Fits d e v j) (w : Wave P) :
    0 ≤ prodR w (det b (v-j-d) j e w) := by
  obtain ⟨_,_,h₁,h₂⟩ := h
  obtain ⟨h₃,h₄⟩ := cas_range hb w
  rw [det_eq,sub_right,sub_right,← cas_adj,scaleR,scaleR,shift_eq,add_right,add_right,
    scaleR,scaleR,prodR_comm (cas b w) w]
  linarith only [h₄,mul_nonneg h₁ (sub_nonneg.mpr h₃),mul_nonneg h₂ (prodR_nn w)]

theorem det_center (ha : ∀ i, a ≠ b i) (hb : Function.Injective b) (c j e : ℝ)
    (w : Wave P) :
    det b c j e (center a b w) = center a b (det b c j e w) := by
  simp only [det_eq,shift_eq,map_sub,map_add,map_smul,
    ← cas_commutes ha hb]

theorem Fits.shift_pos (h : Fits d e v j) : 1/4 < v-j-d := by
  linarith [h.1,h.2.1]

theorem det_shift (ha : ∀ i, a ≠ b i) (hb : Function.Injective b) (h : Fits d e v j)
    (w : Wave P) :
    0 ≤ prodR (shift b (v-j-d) w) (cas b (shift b (v-j-d) w)) -
      j * prodR (shift b (v-j-d) w) (shift b (v-j-d) w) -
      e^2 * prodR (shift b (v-j-d) w) (cas b w) := by
  have h₁ := det_nonneg hb h (center a b w + (1/2:ℝ) • w)
  rw [map_add,map_smul,det_center ha hb] at h₁
  have hh := add_nonneg h₁ (mul_nonneg (sub_nonneg.mpr h.shift_pos.le) (det_nonneg hb h w))
  rw [← shift_form ha hb,det_eq,sub_right,sub_right,scaleR,scaleR] at hh
  exact hh

theorem triplet_block (ha : ∀ i, a ≠ b i) (hr : ∀ i, r ≠ b i)
    (hb : Function.Injective b) (h : Fits d e v j) (w : Wave P) :
    0 ≤ prodR w (cas b w) + d * prodR w (T a r b w) + (v-j)*prodR w w := by
  obtain ⟨h₁,h₂⟩ := center_range ha hb w
  obtain ⟨h₃,h₄⟩ := center_range hr hb w
  rw [T_eq,scaleR,add_right]
  linarith only [h₂,h₄,mul_le_mul_of_nonneg_left (add_le_add h₁ h₃) (sub_nonneg.mpr h.1),
    mul_le_mul_of_nonneg_right h.2.1 (prodR_nn w)]

end Bilayer.Order.Angular
