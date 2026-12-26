module

public import Bilayer.Pole.Channel

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole
open RP Bilayer.Order Bilayer.Dynamic

variable {n : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {d : Bool} {a : Vertex n → ℝ} {k : ℕ}
set_option maxHeartbeats 450000

/-- Frequencies refer to the dimensionless excitation energy (H-E₀)/J. -/
def densityPole (u : Wave (box n g)) (p : Mode n) (t : ℝ) :=
  (spectral (box n g) u (wave (ar p) u) t +
    spectral (box n g) u (wave (ai p) u) t)/(4*vol (box n g))

theorem signed_even (hg : 0 ≤ g) (hu : Ground (box n g) u) (ha : InStrip d 0 k a) :
    0 ≤ (-1:ℝ)^k * ∑ p, reflectWeight d a p * densityAt u p (k+k) := by
  exact wall_sum ha (quadratic_probe hu.1 (k+k)) fun _ _ h => even_wall hg hu (enough h)

theorem signed_pole (hg : 0 ≤ g) (hu : Ground (box n g) u) (ha : InStrip d 0 k a)
    {t : ℝ} (ht : 0 < t) : 0 ≤ ∑ p, reflectWeight d a p * densityPole u p t := by
  have h := wall_sum ha (quadratic_pole hu.1 t) (r:=1) fun c b hb =>
    (show 0 ≤ 1 * _ by rw [one_mul]; exact sub_nonneg.mpr (spectral_wall hg hu hb.onLeft ht))
  rw [one_mul] at h
  exact h

theorem hat_add (a b : Vertex n → ℝ) (p : Mode n) : hat (a+b) p = hat a p + hat b p := by
  simp only [hat,Pi.add_apply,Complex.ofReal_add,add_mul,sum_add_distrib]

theorem hat_sub (a b : Vertex n → ℝ) (p : Mode n) : hat (a-b) p = hat a p - hat b p := by
  simp only [hat,Pi.sub_apply,Complex.ofReal_sub,sub_mul,sum_sub_distrib]

theorem cross_weight (a : Vertex n → ℝ) (d : Bool) (p : Mode n) :
    reflectWeight d a p = (hat a p * conj (hat (shadow (cut d 0) a) p)).re := by
  simp only [reflectWeight,hat_add,hat_sub,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem hat_reflect (M : Wall n) (a : Vertex n → ℝ) (p : Mode n) :
    hat (shadow M a) p = -∑ x, (a x : ℂ) * basis p (flipSite M x) := by
  rw [hat,← sum_neg_distrib]
  refine Fintype.sum_equiv (flip_involutive M).toPerm _ _ fun x => ?_
  simp only [shadow,Function.Involutive.coe_toPerm,flip_involutive M _,Complex.ofReal_neg,neg_mul]

variable {ι : Type} [Fintype ι]

def imprints (v : ι → Vertex n) (f : ι → ℝ) (x : Vertex n) :=
  ∑ i, if v i = x then f i else 0

theorem stationed {v : ι → Vertex n} (f : ι → ℝ) (h : ∀ i, strip d 0 k (v i)) :
    InStrip d 0 k (imprints v f) := by
  intro x hx
  by_contra hn
  have hi (i : ι) : v i ≠ x := fun e => hn (e ▸ h i)
  exact hx (by simp [imprints,hi])

theorem imprint_sum (v : ι → Vertex n) (f : ι → ℝ) (h : Vertex n → ℂ) :
    (∑ x, (imprints v f x : ℂ) * h x) = ∑ i, (f i : ℂ) * h (v i) := by
  simp only [imprints,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (v i)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

theorem gram_kernel (v : ι → Vertex n) (f : ι → ℝ) (d : Bool) (p : Mode n) :
    reflectWeight d (imprints v f) p =
      ∑ i, ∑ j, f i * f j * (-kernel p (v i) (flipSite (cut d 0) (v j))) := by
  rw [cross_weight,hat_reflect,hat,imprint_sum v f,imprint_sum v f (fun x =>
    basis p (flipSite (cut d 0) x))]
  simp only [map_neg,map_sum,sum_mul,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_neg,mul_sum,Complex.neg_re,Complex.re_sum,← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [kernel_val,map_mul,Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

end Bilayer.Pole
