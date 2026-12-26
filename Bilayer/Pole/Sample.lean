module

public import Bilayer.Pole.Price
public import Bilayer.Pole.Branch

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel

variable {n : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {U : Basis (box n g)} {E : Config (box n g) → ℝ}
set_option maxHeartbeats 500000

abbrev Rule := (ℝ → ℝ) →ₗ[ℝ] ℝ
def mono (k : ℕ) (x : ℝ) := x^k
def ray (t x : ℝ) := x / (x^2 + t^2)

def sample (U : Basis (box n g)) (E : Config (box n g) → ℝ) (v : Wave (box n g)) :
    Rule where
  toFun := raw U E v
  map_add' F G := by simp only [raw,Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' c F := by
    simp only [raw,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,mul_sum]

def sampleAt (u : Wave (box n g)) (U : Basis (box n g))
    (E : Config (box n g) → ℝ) (p : Mode n) : Rule :=
  (4*vol (box n g))⁻¹ • (sample U E (wave (ar p) u) + sample U E (wave (ai p) u))

theorem sample_val (p : Mode n) (F : ℝ → ℝ) :
    sampleAt u U E p F =
      (raw U E (wave (ar p) u) F + raw U E (wave (ai p) u) F) / (4*vol (box n g)) := by
  rw [sampleAt,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,div_eq_inv_mul]
  rfl

theorem sample_mono (he : excitation _ u = diagIn U E) (p : Mode n) (k : ℕ) :
    sampleAt u U E p (mono k) = densityAt u p k := by
  simp only [sample_val,densityAt,Dynamic.probe,moment_expansion he]
  rfl

theorem sample_ray (he : excitation _ u = diagIn U E) (p : Mode n) {t : ℝ} (ht : 0 < t) :
    sampleAt u U E p (ray t) = densityPole u p t := by
  rw [sample_val,densityPole,spectral_expansion he _ ht.ne',spectral_expansion he _ ht.ne']
  rfl

theorem sample_positive (ht : ∀ i, 0 ≤ E i) (p : Mode n) {F : ℝ → ℝ}
    (h : ∀ x, 0 ≤ x → 0 ≤ F x) : 0 ≤ sampleAt u U E p F := by
  rw [sample_val]
  have pos (v : Wave (box n g)) : 0 ≤ raw U E v F :=
    sum_nonneg fun i _ => mul_nonneg (h _ (ht i)) (sq_nonneg _)
  exact div_nonneg (add_nonneg (pos _) (pos _)) (mul_pos (by norm_num) (vol_pos _)).le

theorem sample_price (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (he : excitation _ u = diagIn U E) (ht : ∀ i, 0 ≤ E i)
    {p : Mode n} (hl : 0 < lambda g p) {A : ℝ} (ha : 0 ≤ A)
    {F : ℝ → ℝ} (h : ∀ x : ℝ, 0 < x → F x*x ≤ A) :
    sampleAt u U E p F ≤ A/(2*lambda g p) := by
  have hr := raw_price hu (EigenMode.laplace hn hg (ar_eigen p)) hl he ht ha h
  have hi := raw_price hu (EigenMode.laplace hn hg (ai_eigen p)) hl he ht ha h
  rw [sample_val]
  refine le_trans (div_le_div_of_nonneg_right (add_le_add hr hi)
    (mul_pos (by norm_num) (vol_pos _)).le) ?_
  rw [← mul_add,← mul_add,basis_vol]
  have hv := vol_pos (box n g)
  exact le_of_eq (by field_simp; ring)

end Bilayer.Pole
