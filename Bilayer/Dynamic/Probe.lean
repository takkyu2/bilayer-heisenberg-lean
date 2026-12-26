module

public import Bilayer.Order.Moments

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # A spectral inequality using moments through degree three

The constant d below is already the integrated cost of the inverse
moment at a mode. The polynomial acts at every excitation energy. -/

def Envelope (l d w a v b : ℝ) : Prop :=
  0 < l ∧ 0 < d ∧ ∀ t : ℝ, 0 ≤ t →
    0 ≤ 2*l*d + t*(-w + t*(a + t*(-v + t*b)))

def probe (u : Wave (box n g)) (f : Site (box n g) → ℝ) (k : ℕ) :=
  energyMoment _ u (wave f u) k

variable {u : Wave (box n g)} {f : Site (box n g) → ℝ} {l d w a v b : ℝ}

theorem test (h : Ground (box n g) u) (hf : ∀ i, lap f i = l * f i)
    (hl : 0 < l) (U : Basis (box n g)) {t : Config (box n g) → ℝ}
    (ht : excitation _ u = diagIn U t) (r : Config (box n g) → ℝ) :
    2*(∑ i, r i * ‖coordinate U (wave f u) i‖^2) ≤
      (∑ i, t i * (r i*r i) * ‖coordinate U (wave f u) i‖^2) + 2/l * (∑ i, f i^2) := by
  let y := wave f u
  let M := diagIn U r
  have hy : wave (lap f) u = (l:ℂ) • y := by
    funext σ
    simp only [y,wave,diagonalSpin,mode,hf,mul_assoc,← mul_sum,Complex.ofReal_mul,
      Pi.smul_apply,smul_eq_mul]
  have hx : Mᴴ = M := by
    unfold M diagIn
    rw [← Matrix.star_eq_conjTranspose,← map_star,Matrix.star_eq_conjTranspose]
    apply congrArg
    apply Matrix.ext
    intro i j
    by_cases a : i=j
    · subst j; simp
    simp [a,Ne.symm a]
  have he : E u (M *ᵥ y) = ∑ i, t i * (r i*r i) * ‖coordinate U y i‖^2 := by
    have hm (w : Wave (box n g)) : pairing (M *ᵥ y) w = pairing y (M *ᵥ w) := by
      have q := pairing_adjoint M y w
      rw [hx] at q
      exact q.symm
    rw [E,prodR,L,ht,hm,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
    unfold M
    rw [diagIn_mul,diagIn_mul,diagIn_quadratic]
    exact sum_congr rfl fun i _ => by ring
  have hs := susceptibility h (drives_lap f) (M *ᵥ y) (2/l)
  rw [← show wave (lap f) u = diagonalSpin (mode (lap f)) u from rfl,hy,scale_left,
    lap_cost _ hf,he,prodR,diagIn_quadratic] at hs
  rw [← mul_assoc,div_mul_cancel₀ _ hl.ne',show (2/l)^2 * (l*(∑ i, f i^2)/2)
    = 2/l*(∑ i, f i^2) by field_simp] at hs
  exact hs


def dual (l d w t : ℝ) := if t = 0 then w/(4*l*d) else t⁻¹

theorem line (h : Envelope l d w a v b) {t : ℝ} (ht : 0 ≤ t) :
    w*t^0 + v*t^2 ≤ a*t^1 + b*t^3 + 2*l*d *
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
    (hk : Envelope l d w a v b) :
    w*probe u f 0 + v*probe u f 2 ≤
      a*probe u f 1 + b*probe u f 3 + 4*d*(∑ i, f i^2) := by
  obtain ⟨U,t,ht,hu⟩ := spectral_basis h
  let r := fun i => dual l d w (t i)
  let m := fun i => ‖coordinate U (wave f u) i‖^2
  have he := test h hf hk.1 U hu r
  have hl : w*(∑ i, t i^0*m i) + v*(∑ i, t i^2*m i) ≤
      a*(∑ i, t i^1*m i) + b*(∑ i, t i^3*m i) +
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

end Bilayer.Dynamic
