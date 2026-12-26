module

public import Bilayer.Order.Schur

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order.Angular
open Translation Response

variable {P : Period}

/-! # Completing the square in the triplet subspace -/

variable {a r : Site P} {b : Fin 4 → Site P} {d e v j : ℝ}

def block (a r : Site P) (b : Fin 4 → Site P) (d m : ℝ) : EndR P :=
  cas b + d • T a r b + m • (1 : EndR P)

theorem block_eq (a r : Site P) (b : Fin 4 → Site P) (d m : ℝ) (w : Wave P) :
    block a r b d m w = cas b w + d • T a r b w + m • w := rfl

theorem block_adj (a r : Site P) (b : Fin 4 → Site P) (d m : ℝ) (w y : Wave P) :
    prodR (block a r b d m w) y = prodR w (block a r b d m y) := by
  simp only [block_eq,add_left,add_right,scaleL,scaleR,T_adj,cas_adj]

theorem block_mixed (ha : ∀ i, a ≠ b i) (hr : ∀ i, r ≠ b i) (hb : Function.Injective b)
    {w : Wave P} (hw : T a r b w = 0) (d m : ℝ) :
    block a r b d m (X a r b w) = X a r b (shift b (m-d) w) := by
  rw [block_eq,(mixed ha hr hb hw).1,shift_eq,map_add,X_cas ha hr hb,map_smul]
  module

theorem coupled (hne : a ≠ r) (ha : ∀ i, a ≠ b i) (hr : ∀ i, r ≠ b i)
    (hb : Function.Injective b) (h : Fits d e v j) (u t : Wave P) :
    0 ≤ prodR t (block a r b d (v-j) t) + 2*e*prodR t (X a r b (sep a r u)) +
      prodR (sep a r u) (cas b (sep a r u)) - j * prodR (sep a r u) (sep a r u) := by
  obtain ⟨w,hw,hs⟩ := shift_preimage ha hr hb h.shift_pos u
  have ht : T a r b w = 0 := (congrArg (T a r b) hw.symm).trans (kill hne ha hr w).1
  have hm := block_mixed ha hr hb ht d (v-j)
  rw [hs] at hm
  have hd := det_shift ha hb h w
  rw [hs] at hd
  have ht' := triplet_block ha hr hb h (t+e • X a r b w)
  have hh : 0 ≤ prodR (t+e • X a r b w) (block a r b d (v-j) (t+e • X a r b w)) := by
    rwa [block_eq,add_right,add_right,scaleR,scaleR]
  rw [map_add,map_smul,hm,add_left,scaleL,add_right,add_right,scaleR,scaleR,
    ← block_adj a r b d (v-j) (X a r b w),hm,prodR_comm (X a r b (sep a r u)) t,
    prodR_comm (X a r b w) (X a r b (sep a r u)),X_adj _ _ _ (sep a r u),
    (mixed ha hr hb ht).2] at hh
  linarith only [hd,hh]

theorem decoupled (hne : a ≠ r) (ha : ∀ i, a ≠ b i) (hr : ∀ i, r ≠ b i)
    (u : Wave P) :
    prodR (sep a r u) (X a r b (sep a r u)) = 0 ∧
    prodR u (X a r b u) = 2*prodR (u-sep a r u) (X a r b (sep a r u)) := by
  have h := (anti_sep hne ha hr (sep a r u)).2
  rw [sep_sq,add_eq_right] at h
  have he : prodR (sep a r u) (X a r b (sep a r u)) = 0 := by
    rw [sep_adj,h,prodR_zero]
  have h' := congrArg (prodR u) (anti_sep hne ha hr u).2
  rw [add_right,← sep_adj,← X_adj _ _ _ (sep a r u),prodR_comm _ u] at h'
  rw [sub_left,he,sub_zero]
  exact ⟨rfl,by linarith⟩

theorem angular (hne : a ≠ r) (ha : ∀ i, a ≠ b i) (hr : ∀ i, r ≠ b i)
    (hb : Function.Injective b) (h : Fits d e v j) (u : Wave P) :
    0 ≤ prodR u (cas b u) + d*prodR u (T a r b u) + e*prodR u (X a r b u) +
      (v-j)*prodR u u - v*prodR u (sep a r u) := by
  have h₁ := coupled hne ha hr hb h u (u-sep a r u)
  have h₂ := (decoupled hne ha hr u).2
  have hs : prodR (sep a r u) (sep a r u) = prodR u (sep a r u) := by rw [sep_adj,sep_sq]
  have ht : prodR (sep a r u) (T a r b u) = 0 := by rw [sep_adj,(kill hne ha hr u).2,prodR_zero]
  have hb₁ : prodR (sep a r u) (cas b (sep a r u)) = prodR u (cas b (sep a r u)) := by
    rw [sep_adj,sep_cas ha hr,sep_sq]
  have hb₂ : prodR (sep a r u) (cas b u) = prodR u (cas b (sep a r u)) := by
    rw [sep_adj,sep_cas ha hr]
  rw [h₂]
  simp only [block_eq,map_sub,(kill hne ha hr u).1,sub_zero,add_right,scaleR,sub_right,
    sub_left,hs,ht,prodR_zero,hb₁,hb₂,prodR_comm (sep a r u) u] at h₁ ⊢
  linarith only [h₁]

theorem angular_explicit (hne : a ≠ r) (ha : ∀ i, a ≠ b i) (hr : ∀ i, r ≠ b i)
    (hb : Function.Injective b) (h : Fits d e v j) (u : Wave P) :
    0 ≤ 6 * prodR u u - prodR u (allPairs b u)/2 +
      ((d+e)/2)*(2*prodR u u-prodR u (spokes a b u)) +
      ((d-e)/2)*(2*prodR u u-prodR u (spokes r b u)) +
      (v-j)*prodR u u - v/2*prodR u (dif a r u) := by
  have hh := angular hne ha hr hb h u
  simp only [cas_eq,T_eq,X_eq,center_eq,sep_eq,add_right,sub_right,scaleR] at hh
  linarith only [hh]

end Bilayer.Order.Angular
