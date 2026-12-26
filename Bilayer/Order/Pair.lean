module

public import Bilayer.Order.Quartet

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order.Angular
open Translation Response

variable {P : Period}

/-! # Coupling the four planar neighbours to a pair of spins

For the two distinguished spins, sep projects onto the singlet.
The average T of the two central couplings kills this singlet, whereas
their difference X maps it to the triplet sector with T = −1. -/

def sep (a r : Site P) : EndR P := (1/2:ℝ) • (dif a r).restrictScalars ℝ
def T (a r : Site P) (b : Fin 4 → Site P) : EndR P :=
  (1/2:ℝ) • (center a b + center r b)
def X (a r : Site P) (b : Fin 4 → Site P) : EndR P :=
  (1/2:ℝ) • (center a b - center r b)

variable {a r : Site P} {b : Fin 4 → Site P}

theorem sep_eq (a r : Site P) (v : Wave P) : sep a r v = (1/2:ℝ) • dif a r v := rfl
theorem T_eq (a r : Site P) (b : Fin 4 → Site P) (v : Wave P) :
    T a r b v = (1/2:ℝ) • (center a b v + center r b v) := rfl
theorem X_eq (a r : Site P) (b : Fin 4 → Site P) (v : Wave P) :
    X a r b v = (1/2:ℝ) • (center a b v - center r b v) := rfl

theorem sep_swap (a r : Site P) : sep a r = sep r a := by rw [sep,sep,dif_comm]

theorem sep_adj (a r : Site P) (v w : Wave P) :
    prodR (sep a r v) w = prodR v (sep a r w) := by
  rw [sep_eq,sep_eq,scaleL,scaleR,dif_adj]

theorem T_adj (a r : Site P) (b : Fin 4 → Site P) (v w : Wave P) :
    prodR (T a r b v) w = prodR v (T a r b w) := by
  simp only [T_eq,scaleL,scaleR,add_left,add_right,center_adj]

theorem X_adj (a r : Site P) (b : Fin 4 → Site P) (v w : Wave P) :
    prodR (X a r b v) w = prodR v (X a r b w) := by
  simp only [X_eq,scaleL,scaleR,sub_left,sub_right,center_adj]

theorem sep_sq (a r : Site P) (v : Wave P) : sep a r (sep a r v) = sep a r v := by
  apply by_forms
  intro w
  rw [← sep_adj,sep_eq,sep_eq,scaleL,scaleR,scaleR,dif_pair]
  ring

theorem anti_center (h : a ≠ r) (ha : ∀ i, a ≠ b i) (hr : ∀ i, r ≠ b i) (v : Wave P) :
    sep a r (center a b v) + center a b (sep a r v) = X a r b v := by
  have ht : dif a r (spokes a b v) + spokes a b (dif a r v) =
      (4:ℝ) • dif a r v + spokes a b v - spokes r b v := by
    rw [spokes,map_sum,spokes,← sum_add_distrib]
    simp only [dif_triangle h (ha _) (hr _),sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
      Fintype.card_fin,spokes]
    rw [← Nat.cast_smul_eq_nsmul ℝ]; norm_num
  rw [X_eq,center_eq,map_sub,map_smul,center_eq,center_eq,sep_eq,sep_eq]
  have hl : spokes a b ((1/2:ℝ) • dif a r v) = (1/2:ℝ) • spokes a b (dif a r v) := by
    change spokes a b (((1/2:ℝ):ℂ) • dif a r v) = ((1/2:ℝ):ℂ) • spokes a b (dif a r v)
    simp only [spokes,map_smul,smul_sum]
  rw [hl]
  rw [eq_sub_of_add_eq ht]
  module

theorem anti_sep (h : a ≠ r) (ha : ∀ i, a ≠ b i) (hr : ∀ i, r ≠ b i) (v : Wave P) :
    sep a r (T a r b v) + T a r b (sep a r v) = 0 ∧
    sep a r (X a r b v) + X a r b (sep a r v) = X a r b v := by
  have h₁ := anti_center h ha hr v
  have h₂ := anti_center h.symm hr ha v
  rw [sep_swap r a] at h₂
  simp only [T_eq,X_eq,map_smul,map_add,map_sub]
  rw [eq_sub_of_add_eq h₁,eq_sub_of_add_eq h₂,X_eq,X_eq]
  constructor <;> module

theorem kill (h : a ≠ r) (ha : ∀ i, a ≠ b i) (hr : ∀ i, r ≠ b i) (v : Wave P) :
    T a r b (sep a r v) = 0 ∧ sep a r (T a r b v) = 0 := by
  have h₁ := (anti_sep h ha hr v).1
  have h₂ := (anti_sep h ha hr (sep a r v)).1
  have h₃ := congrArg (sep a r) h₁
  rw [map_add,sep_sq,map_zero] at h₃
  rw [sep_sq] at h₂
  have ht := add_left_cancel (h₁.trans h₃.symm)
  rw [← ht,← two_smul ℝ] at h₂
  have he := (smul_eq_zero.mp h₂).resolve_left (by norm_num)
  exact ⟨he,by rwa [he,add_zero] at h₁⟩

theorem sep_cas (ha : ∀ i, a ≠ b i) (hr : ∀ i, r ≠ b i) (v : Wave P) :
    sep a r (cas b v) = cas b (sep a r v) := by
  have he : dif a r (allPairs b v) = allPairs b (dif a r v) := by
    unfold allPairs
    simp only [map_sum,dif_disjoint (ha _) (ha _) (hr _) (hr _)]
  rw [cas_eq,map_sub,map_smul,map_smul,cas_eq,sep_eq,sep_eq,he]
  have hl : allPairs b ((1/2:ℝ) • dif a r v) = (1/2:ℝ) • allPairs b (dif a r v) := by
    change allPairs b (((1/2:ℝ):ℂ) • dif a r v) = ((1/2:ℝ):ℂ) • allPairs b (dif a r v)
    simp only [allPairs,map_smul,smul_sum]
  rw [hl]

theorem X_cas (ha : ∀ i, a ≠ b i) (hr : ∀ i, r ≠ b i) (hb : Function.Injective b) (v : Wave P) :
    X a r b (cas b v) = cas b (X a r b v) := by
  rw [X_eq,X_eq,map_smul,map_sub,cas_commutes ha hb,cas_commutes hr hb]

theorem mixed (ha : ∀ i, a ≠ b i) (hr : ∀ i, r ≠ b i) (hb : Function.Injective b)
    {v : Wave P} (hv : T a r b v = 0) :
    T a r b (X a r b v) = -X a r b v ∧ X a r b (X a r b v) = cas b v := by
  have H : center r b v = -center a b v := by
    rw [T_eq] at hv
    exact eq_neg_of_add_eq_zero_right ((smul_eq_zero.mp hv).resolve_left (by norm_num))
  have hX : X a r b v = center a b v := by rw [X_eq,H]; module
  have h₁ := cas_center ha hb v
  have h₂ := cas_center hr hb v
  rw [H,map_neg] at h₂
  have h₃ : center r b (center a b v) = -cas b v - center a b v := by rw [h₂]; abel
  rw [hX,T_eq,X_eq,h₃,eq_sub_of_add_eq h₁.symm]
  constructor <;> module

end Bilayer.Order.Angular
