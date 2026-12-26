module

public import Bilayer.Isolated.Diagonal

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Isolated
open Translation Response Bilayer.Order

variable {n L : ℕ} {P : Period} {X : Type} [Fintype X]

/-! # Exchange and hopping at distinct sites -/

theorem twice (ψ : XY.Wave X) {x y : X} (h : x ≠ y) :
    2 * hopping ψ x y =
      ∑ τ, if τ x = τ y then 0 else (conj (ψ τ) * ψ (τ ∘ Equiv.swap x y)).re := by
  have ha := congrArg Complex.re (XY.ev_add ψ (XY.hop x y) (XY.hop x y)ᴴ)
  rw [XY.ev_adjoint,Complex.add_re,Complex.conj_re,← two_mul] at ha
  rw [hopping,← ha,XY.ev,Complex.re_sum]
  refine sum_congr rfl fun τ _ => ?_
  rw [XY.exchange_action h]
  split <;> simp

omit [Fintype X] in
theorem signed_term (e : Site P ≃ X) (u : Wave P) (i j : Site P)
    (τ : XY.Config X) (h : τ (e i) ≠ τ (e j)) :
    (conj (convertWave e u τ) * convertWave e u (τ ∘ Equiv.swap (e i) (e j))).re =
    sublatticeSign i.2 * sublatticeSign j.2 *
      (conj (u (bits e τ)) * u (bits e τ ∘ Equiv.swap i j)).re := by
  simp only [convertWave,bits_swap,map_mul,Complex.conj_ofReal]
  rw [mul_mul_mul_comm,← Complex.ofReal_mul,pair_sign (σ:=bits e τ) (i:=i) (j:=j) h,
    Complex.re_ofReal_mul]

theorem hopping_convert (e : Site P ≃ X) (u : Wave P)
    {i j : Site P} (h : i ≠ j) :
    2 * hopping (convertWave e u) (e i) (e j) =
      sublatticeSign i.2 * sublatticeSign j.2 *
        (swapCost u i j - mass u/2 - 2*C u i j) := by
  rw [twice _ (e.injective.ne h),swapCost,mass,C_eq]
  simp only [div_eq_mul_inv,sum_mul,mul_sum,← sum_sub_distrib]
  refine @Fintype.sum_equiv _ _ ℝ ?_ ?_ _ (bits e) _ _ ?_
  intro τ
  split
  next he =>
    have hfix : bits e τ ∘ Equiv.swap i j = bits e τ :=
      funext (Equiv.apply_swap_eq_self (show (bits e τ) i = (bits e τ) j from he))
    rw [hfix,Complex.conj_mul']
    have h' : spin ((bits e τ) i) * spin ((bits e τ) j) = 1 := by
      change spin (τ (e i)) * spin (τ (e j)) = 1
      rw [he]; cases τ (e j) <;> norm_num [spin]
    rw [h',← Complex.ofReal_pow,Complex.ofReal_re]
    ring
  next he =>
    rw [signed_term _ _ _ _ _ he]
    have h' : spin ((bits e τ) i) * spin ((bits e τ) j) = -1 := by
      change spin (τ (e i)) * spin (τ (e j)) = -1
      rw [Bool.eq_not_of_ne he]
      cases τ (e j) <;> norm_num [spin]
    rw [h']
    ring

end Bilayer.Isolated
