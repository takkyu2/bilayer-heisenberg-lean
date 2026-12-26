module

public import Bilayer.Isolated.Basis

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Isolated
open Translation Response Bilayer.Order

variable {n L : ℕ} {P : Period} {X : Type} [Fintype X]


def hopping (ψ : XY.Wave X) (i j : X) := (XY.ev ψ (XY.hop i j)).re
def both (ψ : XY.Wave X) (i j : X) := (XY.ev ψ (XY.hop i i * XY.hop j j)).re
def diagonal (ψ : XY.Wave X) (i j : X) :=
  both ψ i j - (hopping ψ i i + hopping ψ j j)/2 + XY.mass ψ/4

theorem diagonal_eq (ψ : XY.Wave X) (i j : X) :
    diagonal ψ i j = (∑ τ, ‖ψ τ‖^2 * (spin (τ i) * spin (τ j))) / 4 := by
  rw [diagonal]
  simp only [both,hopping,XY.ev,Complex.re_sum,XY.mass,← sum_add_distrib,
    ← sum_sub_distrib,div_eq_mul_inv,sum_mul,← Matrix.mulVec_mulVec,XY.number_action]
  refine sum_congr rfl fun τ _ => ?_
  cases τ i <;> cases τ j <;> simp [spin,Complex.conj_mul',← Complex.ofReal_pow] <;> ring

theorem diagonal_convert (e : Site P ≃ X) (u : Wave P) (i j : Site P) :
    diagonal (convertWave e u) (e i) (e j) = C u i j := by
  rw [diagonal_eq,C_eq]
  congr 1
  refine @Fintype.sum_equiv _ _ ℝ ?_ ?_ _ (bits e) _ _ ?_
  intro τ
  rw [sq_eq]
  rfl

end Bilayer.Isolated
