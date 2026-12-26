module

public import Bilayer.Order.Spokes

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order.Angular
open Translation Response

variable {P : Period}

/-! # Four planar neighbours and a distinguished fifth neighbour

C is twice the scalar product of a spin with the sum of the four
planar neighbours. B is the square of the latter total spin. -/

variable {a : Site P} {b : Fin 4 → Site P}

theorem spokes_quadratic (ha : ∀ i, a ≠ b i) (hb : Function.Injective b) (v : Wave P) :
    prodR (spokes a b v) (spokes a b v) ≤ 5 * prodR v (spokes a b v) := by
  have h := allPairs_nonneg b v
  rw [spokes_pair ha hb] at h
  norm_num at h
  linarith

theorem spokes_five (ha : ∀ i, a ≠ b i) (hb : Function.Injective b) (v : Wave P) :
    prodR v (spokes a b v) ≤ 5 * prodR v v := by
  have h := prodR_nn (((5:ℝ):ℂ) • v - spokes a b v)
  simp only [sub_left,sub_right,prodR_scale,scale_left,spokes_adj a b v v] at h
  linarith [spokes_quadratic ha hb v]

theorem spokes_lower (ha : ∀ i, a ≠ b i) (hb : Function.Injective b) (v : Wave P) :
    0 ≤ 20 * prodR v v - 4 * prodR v (spokes a b v) - prodR v (allPairs b v) / 2 := by
  have h := clique hb v
  rw [spokes_pair ha hb v v,spokes_pair ha hb (allPairs b v) v,spokes_adj a b (allPairs b v),
    prodR_comm (allPairs b v) (spokes a b v),prodR_comm (allPairs b v),
    spokes_pair ha hb (spokes a b v),spokes_pair ha hb (spokes a b (spokes a b v))] at h
  have h₁ := spokes_quadratic ha hb (((4:ℝ):ℂ) • v - spokes a b v)
  have h₂ := spokes_five ha hb (((4:ℝ):ℂ) • v - spokes a b v)
  simp only [spokes_sub,sub_left,sub_right,scale_left,prodR_scale] at h₁ h₂
  rw [spokes_pair ha hb]
  simp only [spokes_adj a b (spokes a b (spokes a b v)) (spokes a b v),
    ← spokes_adj a b v (spokes a b v),spokes_adj a b v v,
    prodR_comm (spokes a b (spokes a b v)) (spokes a b v)] at *
  norm_num at h h₁ h₂ ⊢
  linarith

abbrev EndR (P : Period) := Module.End ℝ (Wave P)

theorem scaleL (r : ℝ) (v w : Wave P) : prodR (r • v) w = r * prodR v w := scale_left v w r
theorem scaleR (r : ℝ) (v w : Wave P) : prodR v (r • w) = r * prodR v w := prodR_scale v w r

theorem zero_of_quad {v : Wave P} (hv : prodR v v ≤ 0) : v = 0 :=
  mass_zero (le_antisymm ((prodR_self v).ge.trans hv) (mass_nonneg _))

theorem by_forms {v w : Wave P} (h : ∀ u, prodR u v = prodR u w) : v = w := by
  apply sub_eq_zero.mp
  apply zero_of_quad
  rw [sub_right,h,sub_self]

def center (a : Site P) (b : Fin 4 → Site P) : EndR P :=
  (2:ℝ) • (1 : EndR P) - ∑ i, (dif a (b i)).restrictScalars ℝ

def cas (b : Fin 4 → Site P) : EndR P :=
  (6:ℝ) • (1 : EndR P) - (1/2:ℝ) • ∑ i, ∑ j, (dif (b i) (b j)).restrictScalars ℝ

theorem center_eq (a : Site P) (b : Fin 4 → Site P) (v : Wave P) :
    center a b v = (2:ℝ) • v - spokes a b v := by
  simp only [center,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.sum_apply,LinearMap.restrictScalars_apply,spokes]; rfl

theorem cas_eq (b : Fin 4 → Site P) (v : Wave P) :
    cas b v = (6:ℝ) • v - (1/2:ℝ) • allPairs b v := by
  simp only [cas,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.sum_apply,LinearMap.restrictScalars_apply,allPairs]; rfl

theorem center_adj (a : Site P) (b : Fin 4 → Site P) (v w : Wave P) :
    prodR (center a b v) w = prodR v (center a b w) := by
  simp only [center_eq,sub_left,sub_right,scaleL,scaleR,spokes_adj]

theorem cas_adj (b : Fin 4 → Site P) (v w : Wave P) :
    prodR (cas b v) w = prodR v (cas b w) := by
  simp only [cas_eq,sub_left,sub_right,scaleL,scaleR,allPairs,prodR_sum,sum_prodR,dif_adj]

theorem cas_center (ha : ∀ i, a ≠ b i) (hb : Function.Injective b) (v : Wave P) :
    cas b v = center a b (center a b v) + center a b v := by
  apply by_forms
  intro w
  rw [add_right,← center_adj]
  simp only [cas_eq,center_eq,sub_left,sub_right,scaleL,scaleR,
    spokes_pair ha hb,spokes_adj a b w v]
  norm_num
  ring

theorem cas_commutes (ha : ∀ i, a ≠ b i) (hb : Function.Injective b) (v : Wave P) :
    cas b (center a b v) = center a b (cas b v) := by
  rw [cas_center ha hb,cas_center ha hb,map_add]

theorem cas_range (hb : Function.Injective b) (v : Wave P) :
    prodR v (cas b v) ≤ 6 * prodR v v ∧
    0 ≤ prodR (cas b v) (cas b v) - 8 * prodR v (cas b v) + 12 * prodR v v := by
  have h := clique hb v
  norm_num at h
  simp only [cas_eq,sub_left,sub_right,scaleL,scaleR,prodR_comm (allPairs b v) v]
  constructor <;> linarith [allPairs_nonneg b v]

theorem center_range (ha : ∀ i, a ≠ b i) (hb : Function.Injective b) (v : Wave P) :
    -3 * prodR v v ≤ prodR v (center a b v) ∧
    0 ≤ prodR v (cas b v) + 4 * prodR v (center a b v) + 6 * prodR v v := by
  simp only [cas_eq,center_eq,sub_right,scaleR]
  constructor <;> linarith [spokes_lower ha hb v,spokes_five ha hb v]

end Bilayer.Order.Angular
