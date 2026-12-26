module

public import Bilayer.Weak.Observable

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Weak
open Translation Response Bilayer.Order Bilayer.Isolated

variable {n L : ℕ} {P : Period} {u v : Wave (plane n)} {F : Finset Cell}

/-! # Applying the energy penalty without unit normalization -/

theorem dotSpin_smul (u : Wave P) (i j : Site P) (c : ℂ) :
    dotSpin (c • u) i j = ‖c‖^2 * dotSpin u i j := by
  have hd (x y : ℂ) : (conj (c*x) * (c*y)).re = ‖c‖^2 * (conj x * y).re := by
    rw [map_mul,show conj c * conj x * (c * y) = c * conj c * (conj x * y) by ring,
      Complex.mul_conj,Complex.re_ofReal_mul,Complex.normSq_eq_norm_sq]
  simp only [dotSpin,swapCost,mass_scale,Pi.smul_apply,smul_eq_mul,hd,← mul_sum]
  split <;> ring

theorem planar_smul (F : Finset Cell) (u : Wave (plane n)) (c : ℂ) :
    planar F (c • u) = ‖c‖^2 * planar F u := by
  simp only [planar,sample,dotSpin_smul,mul_left_comm (_ * XY.Square.stagger _) (‖c‖^2),
    ← mul_sum,← mul_div_assoc]

theorem energy_smul (u : Wave P) (c : ℂ) :
    energy P (c • u) = ‖c‖^2 * energy P u := by
  simpa only [residue_self,zero_mul,sub_zero] using residue_scale 0 c u

def signedEstimate (r : ℝ) (F : Finset Cell) (a m : ℝ) (v u : Wave (plane n)) : Prop :=
  (Fintype.card (Rung n):ℝ) * a * mass u ≤
    r * planar F u + m/2 * (energy (plane n) u - energy (plane n) v * mass u)

theorem signed_homogeneous {r a m : ℝ} (h : ∀ w : Wave (plane n), mass w = 1 → signedEstimate r F a m v w)
    (u : Wave (plane n)) : signedEstimate r F a m v u := by
  rcases (mass_nonneg u).eq_or_lt with h0|hp
  · have hu := mass_zero h0.symm
    subst u
    simp [signedEstimate,planar,sample,dotSpin,mass,energy,swapCost]
  let c : ℂ := ↑(Real.sqrt (mass u))⁻¹
  have hc : ‖c‖^2 = (mass u)⁻¹ := by simp [c,sq_abs,Real.sq_sqrt hp.le,inv_pow]
  have he := h (c • u) (by rw [mass_scale,hc,inv_mul_cancel₀ hp.ne'])
  unfold signedEstimate at he ⊢
  rw [mass_scale,planar_smul,energy_smul,hc] at he
  apply le_of_mul_le_mul_left _ (inv_pos.mpr hp)
  linarith


abbrev estimate := @signedEstimate n 1

theorem homogeneous {a m : ℝ} (h : ∀ w : Wave (plane n), mass w = 1 → estimate F a m v w)
    (u : Wave (plane n)) : estimate F a m v u :=
  signed_homogeneous h u

theorem value_diff (h : side n = L+3) (hu : mass u = 1) (hv : mass v = 1) :
    XY.volume L * (value (XY.averaged L (liftWave h u)) - value (XY.averaged L (liftWave h v))) =
    (energy (plane n) u - energy (plane n) v) / 2 := by
  rw [value,XY.Square.averaged_energy,XY.Square.averaged_energy,← sub_div,
    mul_div_cancel₀ _ (XY.volume_pos _).ne',scale_identity,scale_identity,hu,hv]
  ring

theorem signed_finite {a r : ℝ}
    (ha : ∀ η, XY.Square.Minimizes (1/2) 1 2 η → a < r * score F η) :
    ∃ m : ℕ, 0 < m ∧ ∀ n ≥ m, Set.InjOn (wrap n) F →
      ∀ v : Wave (plane n), Ground (plane n) v →
      ∀ u : Wave (plane n), signedEstimate r F a m v u := by
  obtain ⟨m,hm,he⟩ := signed_penalty ha
  refine ⟨m,hm,fun n hn hi v hv => signed_homogeneous fun u hu => ?_⟩
  let L := side n - 3
  have hs : side n = L + 3 := by unfold L side; omega
  have hl : m ≤ L := by unfold L side; omega
  have hv' := Isolated.ground hs hv
  have h₁ := he L hl (liftWave hs u) _ ((mass_eq _ _).trans hu) hv'
  have h₂ := mul_le_mul_of_nonneg_left h₁ (XY.volume_pos L).le
  rw [mul_add,mul_left_comm (XY.volume L) r,planar_eq hs hu hi,mul_left_comm (XY.volume L) (m:ℝ),
    value_diff hs hu hv.1,volume_eq hs] at h₂
  rw [signedEstimate,hu]
  linarith

theorem finite_penalty (h : Detection) (hF : F.Nonempty) {a : ℝ} (ha : a < 81/10000) :
    ∃ m : ℕ, 0 < m ∧ ∀ n ≥ m, Set.InjOn (wrap n) F →
      ∀ v : Wave (plane n), Ground (plane n) v →
      ∀ u : Wave (plane n), estimate F a m v u :=
  signed_finite (r:=1) (fun _ hm => by rw [one_mul]; exact ha.trans_le (score_bound h hF hm))

end Bilayer.Weak
