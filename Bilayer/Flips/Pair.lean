module

public import Bilayer.Flips.Signs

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

theorem weighted (u : Wave P) (σ : Config P) (i j : Site P) (a b : Bool) :
    |(conj (marshall u σ) * (↑(spin a) * (↑(spin b) * marshall u (step2 i j σ)))).re| =
      η i j * (conj (marshall u σ) * marshall u (step2 i j σ)).re := by
  rw [term2]
  simp only [marshall,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
  have hp (τ : Config P) : |parity τ| = 1 := by
    have h := parity_sq τ
    nlinarith [sq_abs (parity τ),abs_nonneg (parity τ)]
  cases a <;> cases b <;> simp [spin,abs_mul,hp]

theorem pair (u : Wave P) (i j k l : Site P) :
    |mixed (marshall u) i j k l| ≤ η i j * avg (marshall u) (T i * T j) := by
  simp only [mixed,avg,prodR,pairing,Complex.re_sum,mul_apply_eq_comp,T_apply,X_apply,
    ← step2.eq_def,mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans_eq ?_
  exact sum_congr rfl fun σ _ => weighted u σ i j _ _

theorem controlled {v : Wave (box n g)} (hg : 0 ≤ g) (hv : Ground (box n g) v)
    {i j k l : Site (box n g)} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    |4 * twoD v i j k l - twoD v i k j l - twoD v i l j k| ≤
      10 * η i j * oneD v i j := by
  obtain ⟨c,hc,hv'⟩ := marshal hg hv
  obtain ⟨d,hd,ht⟩ := alignment hg hv
  have h := pair v i j k l
  rw [hv',mixed,avg_scale hc,avg_scale hc] at h
  rw [← thirty hd ht (box_singlet hg hv) hjk hjl hkl,← double hd ht,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 30)]
  unfold mixed
  linarith only [h]

end Bilayer.Dynamic.Flips
