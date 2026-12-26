module

public import Bilayer.Flips.Cross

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

theorem both (hij : i ≠ j) (hkl : k ≠ l) (u : Wave P) :
    0 ≤ η i j * η k l *
      (prodR (channel i j (marshall u)) (channel k l (marshall u)) +
       prodR (current i j (marshall u)) (current k l (marshall u))) := by
  simp only [prodR,pairing,Complex.re_sum,← sum_add_distrib,mul_sum]
  exact sum_nonneg fun σ _ => step_pair hij hkl u σ

theorem channel_smul (c : ℂ) (i j : Site P) (u : Wave P) :
    channel i j (c • u) = c • channel i j u := by
  simp only [channel,map_smul,smul_sub]

theorem crossed {v : Wave (box n g)} (hg : 0 ≤ g) (hv : Ground (box n g) v)
    {i j k l : Site (box n g)} (hij : i ≠ j) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    0 ≤ η i j * η k l * (3 * twoD v i j k l + 3 * twoD v i k j l - 2 * twoD v i l j k) := by
  obtain ⟨c,hc,hv'⟩ := marshal hg hv
  obtain ⟨d,hd,ht⟩ := alignment hg hv
  have hm := both hij hkl v
  simp only [hv',channel_smul,map_smul,scale_both,hc,one_pow,one_mul] at hm
  have he : 3 * twoD v i j k l + 3 * twoD v i k j l - 2 * twoD v i l j k =
      (prodR (channel i j v) (channel k l v) +
        prodR (current i j v) (current k l v)) * (15/2) := by
    rw [channel_pair hd ht]
    linarith only [fifth hd ht (box_singlet hg hv) hjk hjl hkl i,flow_off hd ht hij hkl hjk hjl]
  rw [he,← mul_assoc]
  exact mul_nonneg hm (by norm_num)

theorem first {v : Wave (box n g)} (hg : 0 ≤ g) (hv : Ground (box n g) v)
    (i j : Site (box n g)) : 0 ≤ η i j * oneD v i j := by
  obtain ⟨c,hc,hv'⟩ := marshal hg hv
  obtain ⟨d,hd,ht⟩ := alignment hg hv
  have hm := positive v i j
  rw [hv',avg_scale hc] at hm
  rw [← double hd ht]
  linarith only [hm]

end Bilayer.Dynamic.Flips
