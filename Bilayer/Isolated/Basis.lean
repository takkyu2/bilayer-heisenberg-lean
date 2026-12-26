module

public import Bilayer.Order.Isotropy
public import XXZ.Components

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Isolated
open Translation Response Bilayer.Order

variable {n L : ℕ} {P : Period} {X : Type}

/-! # The bipartite sign and the occupation basis -/

def bits (e : Site P ≃ X) : XY.Config X ≃ Config P where
  toFun τ := τ ∘ e
  invFun σ := σ ∘ e.symm
  left_inv τ := by funext x; simp
  right_inv σ := by funext i; simp

def convertWave (e : Site P ≃ X) (u : Wave P) : XY.Wave X :=
  fun τ => ↑(parity (bits e τ)) * u (bits e τ)

theorem onto (e : Site P ≃ X) : Function.Surjective (convertWave e) := by
  intro ψ
  refine ⟨fun σ => ↑(parity σ) * ψ ((bits e).symm σ),?_⟩
  funext τ
  rw [convertWave,Equiv.symm_apply_apply,← mul_assoc,← sq,← Complex.ofReal_pow,
    parity_sq,Complex.ofReal_one,one_mul]

theorem sq_eq (e : Site P ≃ X) (u : Wave P) (τ : XY.Config X) :
    ‖convertWave e u τ‖^2 = ‖u (bits e τ)‖^2 := by
  rw [convertWave,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,parity_sq,one_mul]

theorem mass_eq [Fintype X] (e : Site P ≃ X) (u : Wave P) : XY.mass (convertWave e u) = mass u := by
  simp only [XY.mass,sq_eq]
  unfold mass
  refine @Fintype.sum_equiv _ _ ℝ ?_ ?_ _ (bits e) _ _ ?_
  intro τ; rfl

theorem bits_swap (e : Site P ≃ X) (τ : XY.Config X) (i j : Site P) :
    bits e (τ ∘ Equiv.swap (e i) (e j)) = (bits e τ) ∘ Equiv.swap i j := by
  funext k
  change τ (Equiv.swap (e i) (e j) (e k)) = τ (e (Equiv.swap i j k))
  by_cases h : k = i
  · subst k; simp
  by_cases h' : k = j
  · subst k; simp
  rw [Equiv.swap_apply_of_ne_of_ne (e.injective.ne h) (e.injective.ne h'),
    Equiv.swap_apply_of_ne_of_ne h h']

theorem parity_toggle (σ : Config P) (i : Site P) :
    parity (toggle i σ) = spin i.2 * parity σ := by
  rcases i with ⟨r,_|_⟩
  · rw [parity_toggle_A]; simp [spin]
  rw [parity_toggle_B]; simp [spin]

theorem pair_switch {σ : Config P} {i j : Site P} (h : σ i ≠ σ j) :
    σ ∘ Equiv.swap i j = toggle j (toggle i σ) := by
  have hij : i ≠ j := ne_of_apply_ne σ h
  funext k
  by_cases hk : k = i
  · subst k
    rw [Function.comp_apply,Equiv.swap_apply_left,toggle_other _ hij]
    simpa [toggle] using Bool.eq_not_of_ne (Ne.symm h)
  by_cases hk' : k = j
  · subst k
    rw [Function.comp_apply,Equiv.swap_apply_right]
    simpa [toggle,hij.symm] using Bool.eq_not_of_ne h
  rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hk hk',toggle_other _ hk',toggle_other _ hk]

theorem pair_sign {σ : Config P} {i j : Site P} (h : σ i ≠ σ j) :
    parity σ * parity (σ ∘ Equiv.swap i j) = sublatticeSign i.2 * sublatticeSign j.2 := by
  rw [pair_switch h,parity_toggle,parity_toggle]
  have h' : ∀ b, spin b = -sublatticeSign b := by intro b; cases b <;> norm_num [spin,sublatticeSign]
  rw [h',h']
  linear_combination sublatticeSign i.2 * sublatticeSign j.2 * parity_sq σ

end Bilayer.Isolated
