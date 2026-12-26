module

public import Bilayer.Pole.Sample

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

def integrated (u : Wave (box n g)) (U : Basis (box n g))
    (E : Config (box n g) → ℝ) (p : Mode n) : Rule :=
  (2:ℝ)⁻¹ • (sampleAt u U E p + sampleAt u U E (flipM p))

theorem integrated_val (p : Mode n) (F : ℝ → ℝ) :
    integrated u U E p F =
      (sampleAt u U E p F + sampleAt u U E (flipM p) F)/2 := by
  rw [integrated,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,div_eq_inv_mul]

theorem integrated_price (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (he : excitation _ u = diagIn U E) (ht : ∀ i, 0 ≤ E i)
    {p : Mode n} (hl : 0 < lambda g p) {A : ℝ} (ha : 0 ≤ A)
    {F : ℝ → ℝ} (h : ∀ x : ℝ, 0 < x → F x*x ≤ A) :
    integrated u U E p F ≤ A/(2*lambda g p) := by
  have h₀ := sample_price hn hg hu he ht hl ha h
  have hl' : 0 < lambda g (flipM p) := by rwa [flip_lambda]
  have h₁ := sample_price hn hg hu he ht hl' ha h
  rw [flip_lambda] at h₁
  rw [integrated_val]
  linarith only [h₀,h₁]

/-- The same positive linear functional works for all moments and all
positive frequencies. The inverse price may vanish. -/
theorem spectral_rule (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u) :
    ∃ I : Mode n → Rule,
      (∀ p k, I p (mono k) = spectrum u p k) ∧
      (∀ p t, 0 < t → I p (ray t) = resolvent u p t) ∧
      (∀ p F, (∀ x, 0 ≤ x → 0 ≤ F x) → 0 ≤ I p F) ∧
      (∀ p, 0 < lambda g p → ∀ A : ℝ, 0 ≤ A →
        ∀ F, (∀ x : ℝ, 0 < x → F x*x ≤ A) → I p F ≤ A/(2*lambda g p)) := by
  obtain ⟨U,E,ht,he⟩ := spectral_basis hu
  refine ⟨integrated u U E,?_,?_,?_,?_⟩
  · intro p k
    rw [integrated_val,sample_mono he,sample_mono he]
    rfl
  · intro p t hp
    rw [integrated_val,sample_ray he _ hp,sample_ray he _ hp]
    rfl
  · intro p F h
    rw [integrated_val]
    exact div_nonneg (add_nonneg (sample_positive ht _ h) (sample_positive ht _ h))
      (by norm_num)
  · intro p hl A ha F h
    exact integrated_price hn hg hu he ht hl ha h

end Bilayer.Pole
