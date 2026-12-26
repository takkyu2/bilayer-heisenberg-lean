module

public import Bilayer.Dynamic.Probe

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Both layer branches in a positive-frequency inequality -/

def densityAt (u : Wave (box n g)) (p : Mode n) (k : ℕ) :=
  (probe u (ar p) k + probe u (ai p) k) / (4 * vol (box n g))

def spectrum (u : Wave (box n g)) (p : Mode n) (k : ℕ) :=
  (densityAt u p k + densityAt u (flipM p) k)/2

variable {u : Wave (box n g)} {p : Mode n} {d w a v b : ℝ}

@[simp] theorem probe_zero (u : Wave (box n g)) (f : Site (box n g) → ℝ) :
    probe u f 0 = mass (wave f u) := by
  simp only [probe,energyMoment,pow_zero,Matrix.one_mulVec,pairing_self,Complex.ofReal_re]

@[simp] theorem probe_one (u : Wave (box n g)) (f : Site (box n g) → ℝ) :
    probe u f 1 = E u (wave f u) := by
  rw [probe,energyMoment,pow_one]; rfl

@[simp] theorem at_zero (u : Wave (box n g)) (p : Mode n) :
    densityAt u p 0 = intensity u p := by
  erw [densityAt,probe_zero,probe_zero,intensity]

@[simp] theorem at_one (hg : 0 ≤ g) (hu : Ground (box n g) u) (p : Mode n) :
    densityAt u p 1 = fsum u p := by
  erw [densityAt,probe_one,probe_one,energy_sum hg hu]
  field_simp [(vol_pos (box n g)).ne']

theorem spectrum_zero (u : Wave (box n g)) (p : Mode n) :
    spectrum u p 0 = structureF u p := by simp [spectrum,structureF]

theorem spectrum_one (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u) (p : Mode n) :
    spectrum u p 1 = (4+4*zeta p)*planeC u + g*(1+parityM p)*rungC u := by
  rw [spectrum,at_one hg hu,at_one hg hu,fsum_pair hn hg]; ring

theorem densityAt_le (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (h : Envelope (lambda g p) d w a v b) :
    w*densityAt u p 0 + v*densityAt u p 2 ≤
      a*densityAt u p 1 + b*densityAt u p 3 + d := by
  have h₁ := probe_bound hu (EigenMode.laplace hn hg (ar_eigen p)) h
  have h₂ := probe_bound hu (EigenMode.laplace hn hg (ai_eigen p)) h
  unfold densityAt
  have hV := vol_pos (box n g)
  field_simp
  linear_combination h₁ + h₂ + 4*d * (basis_vol g p)

theorem spectral_bound (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (h : Envelope (lambda g p) d w a v b) :
    w*structureF u p + v*spectrum u p 2 ≤
      a*((4+4*zeta p)*planeC u+g*(1+parityM p)*rungC u) + b*spectrum u p 3 + d := by
  have h' : Envelope (lambda g (flipM p)) d w a v b := by rwa [flip_lambda]
  rw [← spectrum_zero,← spectrum_one hn hg hu]
  unfold spectrum
  linear_combination densityAt_le hn hg hu h / 2 + densityAt_le hn hg hu h' / 2

end Bilayer.Dynamic
