module

public import Bilayer.Flips.Three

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

def η (i j : Site P) := spin i.2 * spin j.2

def step2 (i j : Site P) (σ : Config P) := toggle j (toggle i σ)

theorem parity_step (σ : Config P) (i : Site P) :
    parity (toggle i σ) = spin i.2 * parity σ := by
  rcases i with ⟨r,_|_⟩ <;> simp [spin,parity_toggle_A,parity_toggle_B]

theorem parity_step2 (σ : Config P) (i j : Site P) :
    parity (step2 i j σ) = η i j * parity σ := by
  rw [step2,parity_step,parity_step,η]; ring

theorem marshal {v : Wave (box n g)} (hg : 0 ≤ g) (hv : Ground (box n g) v) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ marshall v = c • v := by
  apply box_unique hg hv
  exact ⟨(marshall_mass _).trans hv.1,fun φ hφ => (marshall_energy _).trans (hv.2 φ hφ)⟩

theorem sign_squared (i j : Site P) : η i j * η i j = 1 := by
  rw [η,mul_mul_mul_comm,spin_sq,spin_sq,mul_one]

theorem term2 (u : Wave P) (σ : Config P) (i j : Site P) :
    η i j * (conj (marshall u σ) * marshall u (step2 i j σ)).re =
      ‖u σ‖ * ‖u (step2 i j σ)‖ := by
  simp only [marshall,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re,parity_step2]
  calc
    _ = (η i j * η i j) * parity σ ^ 2 * (‖u σ‖ * ‖u (step2 i j σ)‖) := by ring
    _ = _ := by rw [parity_sq,sign_squared,one_mul,one_mul]

theorem positive (u : Wave P) (i j : Site P) : 0 ≤ η i j * avg (marshall u) (T i * T j) := by
  simp only [avg,prodR,pairing,Complex.re_sum,mul_apply_eq_comp,T_apply,← step2.eq_def,mul_sum]
  exact sum_nonneg fun σ _ => by rw [term2]; positivity

end Bilayer.Dynamic.Flips
