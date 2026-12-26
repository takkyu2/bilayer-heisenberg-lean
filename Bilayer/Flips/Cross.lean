module

public import Bilayer.Flips.Pair

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic.Flips
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}
variable {i j k l : Site P} {u : Wave P} {z : ℂ}

def channel (i j : Site P) (u : Wave P) := scalar i j u - X i (X j u)

theorem channel_apply (hij : i ≠ j) (u : Wave P) (σ : Config P) :
    channel i j u σ = (1 - (spin (σ i):ℂ) * spin (σ j)) * u (step2 i j σ) := by
  simp only [channel,scalar,LinearMap.sub_apply,LinearMap.add_apply,mul_apply_eq_comp,
    Pi.sub_apply,Pi.add_apply,T_apply,R_apply,toggle_other _ (Ne.symm hij),step2]
  ring

theorem current_apply (hij : i ≠ j) (u : Wave P) (σ : Config P) :
    current i j u σ = ((spin (σ j):ℂ) - spin (σ i)) * u (step2 i j σ) := by
  simp only [cross_X hij,LinearMap.sub_apply,Pi.sub_apply,mul_apply_eq_comp,T_apply,R_apply,
    toggle_other _ (Ne.symm hij),step2]
  ring

theorem channel_pair (hz : ‖z‖ = 1) (h : aligned z u) (i j k l : Site P) :
    prodR (channel i j u) (channel k l u) = twoD u i j k l / 3 + diag u i j k l := by
  have ht := three_axes hz (h.scalar' i j) h k l
  have ht' := three_axes hz (h.scalar' k l) h i j
  rw [prodR_comm (scalar k l u),prodR_comm (scalar k l u)] at ht'
  have hd : prodR (X i (X j u)) (X k (X l u)) = diag u i j k l := by
    rw [X_adj,X_adj,diag,avg]
    simp only [mul_apply_eq_comp]
    rw [← mul_apply_eq_comp, (X_X j i).eq]
    rfl
  rw [channel,channel,sub_left,sub_right,sub_right,hd,twoD]
  linarith only [ht,ht']

theorem point_sign (a b c d : Bool) :
    0 ≤ (1-spin a*spin b) * (1-spin c*spin d) + (spin b-spin a) * (spin d-spin c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [spin]

theorem step_pair (hij : i ≠ j) (hkl : k ≠ l) (u : Wave P) (σ : Config P) :
    0 ≤ η i j * η k l *
      ((conj (channel i j (marshall u) σ) * channel k l (marshall u) σ).re +
       (conj (current i j (marshall u) σ) * current k l (marshall u) σ).re) := by
  simp only [channel_apply hij,channel_apply hkl,current_apply hij,current_apply hkl,
    marshall,← Complex.ofReal_one,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.conj_ofReal,
    Complex.ofReal_re,parity_step2]
  have hv := point_sign (σ i) (σ j) (σ k) (σ l)
  have he : (η i j * η i j) * (η k l * η k l) * parity σ ^ 2 = 1 := by
    rw [sign_squared,sign_squared,parity_sq,one_mul,one_mul]
  have ha := mul_nonneg hv
    (mul_nonneg (norm_nonneg (u (step2 i j σ))) (norm_nonneg (u (step2 k l σ))))
  have hp : 0 ≤ (η i j * η i j) * (η k l * η k l) * parity σ ^ 2 := by rw [he]; norm_num
  convert mul_nonneg hp ha using 1
  ring

end Bilayer.Dynamic.Flips
