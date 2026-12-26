module

public import Bilayer.Dynamic.Modes
public import Bilayer.Signal.Band

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Quintic
open Cert

open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open Signal
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # A frequency inequality through the fourth spectral moment -/

def Admits (l d w a v b c : ℝ) : Prop :=
  0 < l ∧ 0 < d ∧ ∀ t : ℝ, 0 ≤ t →
    0 ≤ 2*l*d + t*(-w + t*(a + t*(-v + t*(b+t*c))))

variable {u : Wave (box n g)} {f : Site (box n g) → ℝ} {p : Mode n}
variable {l d w a v b c : ℝ}

theorem line (h : Admits l d w a v b c) {t : ℝ} (ht : 0 ≤ t) :
    w*t^0 + v*t^2 ≤ a*t^1 + b*t^3 + c*t^4 + 2*l*d *
      (2*dual l d w t - t*(dual l d w t*dual l d w t)) := by
  rcases ht.eq_or_lt with e|e
  · obtain ⟨hl,hd,_⟩ := h
    subst t
    simp [dual]
    exact le_of_eq (by field_simp; ring)
  rw [dual,ite_eq_right e.ne']
  apply le_of_mul_le_mul_left _ e
  field_simp
  linarith only [h.2.2 t ht]

theorem probe_bound (h : Ground (box n g) u) (hf : ∀ i, lap f i = l * f i)
    (hk : Admits l d w a v b c) :
    w*probe u f 0 + v*probe u f 2 ≤
      a*probe u f 1 + b*probe u f 3 + c*probe u f 4 + 4*d*(∑ i, f i^2) := by
  obtain ⟨U,t,ht,hu⟩ := spectral_basis h
  let r := fun i => dual l d w (t i)
  let m := fun i => ‖coordinate U (wave f u) i‖^2
  have he := Dynamic.test h hf hk.1 U hu r
  have hl : w*(∑ i, t i^0*m i) + v*(∑ i, t i^2*m i) ≤
      a*(∑ i, t i^1*m i) + b*(∑ i, t i^3*m i) + c*(∑ i, t i^4*m i) +
      2*l*d * (2*(∑ i, r i*m i) - ∑ i, t i*(r i*r i)*m i) := by
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    have hm : 0 ≤ m i := sq_nonneg _
    unfold r
    linear_combination (m i)*(line hk (ht i))
  have hp : 0 < 2*l*d := mul_pos (mul_pos (by norm_num) hk.1) hk.2.1
  have hcomp : 2*l*d*(2/l*(∑ i, f i^2)) = 4*d*(∑ i, f i^2) := by
    have := hk.1
    field_simp; ring
  simp only [probe,moment_expansion hu]
  rw [← hcomp]
  exact hl.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add'.mpr he) hp.le))

theorem densityAt_le (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (h : Admits (lambda g p) d w a v b c) :
    w*densityAt u p 0 + v*densityAt u p 2 ≤
      a*densityAt u p 1 + b*densityAt u p 3 + c*densityAt u p 4 + d := by
  have h₁ := probe_bound hu (EigenMode.laplace hn hg (ar_eigen p)) h
  have h₂ := probe_bound hu (EigenMode.laplace hn hg (ai_eigen p)) h
  unfold densityAt
  have hV := vol_pos (box n g)
  field_simp
  linear_combination h₁ + h₂ + 4*d * (basis_vol g p)

theorem spectral_bound (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (h : Admits (lambda g p) d w a v b c) :
    w*structureF u p + v*Dynamic.spectrum u p 2 ≤
      a*((4+4*zeta p)*planeC u+g*(1+parityM p)*rungC u) + b*Dynamic.spectrum u p 3 + c*Dynamic.spectrum u p 4 + d := by
  have h' : Admits (lambda g (flipM p)) d w a v b c := by rwa [flip_lambda]
  rw [← spectrum_zero,← spectrum_one hn hg hu]
  unfold Dynamic.spectrum
  linear_combination densityAt_le hn hg hu h / 2 + densityAt_le hn hg hu h' / 2

end Bilayer.Quintic
