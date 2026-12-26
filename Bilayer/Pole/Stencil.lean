module

public import Bilayer.Pole.Joint

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {n : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {m : ℕ} {ι : Type} [Fintype ι]
set_option maxHeartbeats 500000

/-- The entries are signed. In particular, odd moments used as upper bounds
enter with a minus sign. The coefficient of the atom is separate. -/
def stencil (w : Fin m → ℝ) (ν b : ι → ℝ) : ℝ → ℝ :=
  (∑ k, w k • mono k.val) + (∑ i, b i • ray (ν i))

def observed (u : Wave (box n g)) (p : Mode n) (w : Fin m → ℝ) (ν b : ι → ℝ) :=
  (∑ k, w k * spectrum u p k.val) + ∑ i, b i * resolvent u p (ν i)

theorem stencil_eval (w : Fin m → ℝ) (ν b : ι → ℝ) (x : ℝ) :
    stencil w ν b x =
    (∑ k, w k * x^k.val) + (∑ i, b i * (x/(x^2+(ν i)^2))) := by
  simp only [stencil,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mono,ray]

theorem observe (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (p : Mode n) (w : Fin m → ℝ) {ν : ι → ℝ} (b : ι → ℝ) (ht : ∀ i, 0 < ν i)
    {A : ℝ} (ha : 0 ≤ A) (hl : 0 < lambda g p)
    (h : ∀ x : ℝ, 0 < x → stencil w ν b x*x ≤ A) :
    observed u p w ν b ≤ A/(2*lambda g p) := by
  obtain ⟨I,hk,hr,_,hi⟩ := spectral_rule hn hg hu
  have h' := hi p hl A ha _ h
  have hv (i : ι) := hr p (ν i) (ht i)
  simpa only [stencil,observed,map_add,map_sum,map_smul,smul_eq_mul,hk,hv] using h'

theorem observe_at_origin (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (p : Mode n) (w : Fin m → ℝ) {ν : ι → ℝ} (b : ι → ℝ) (ht : ∀ i, 0 < ν i)
    {α : ℝ} (h : ∀ x : ℝ, 0 ≤ x → stencil w ν b x ≤ α) :
    observed u p w ν b ≤ α * structureF u p := by
  obtain ⟨I,hk,hr,hpos,_⟩ := spectral_rule hn hg hu
  have h' := hpos p (α • mono 0 - stencil w ν b) (by
    intro x hx
    simpa only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mono,pow_zero,mul_one,sub_nonneg] using h x hx)
  have hv (i : ι) := hr p (ν i) (ht i)
  simpa only [stencil,observed,map_sub,map_add,map_sum,map_smul,smul_eq_mul,hk,hv,
    spectrum_zero,sub_nonneg] using h'

theorem lambda_pos (hg : 0 < g) (p : Mode n) (hp : p ≠ (0,false)) :
    0 < lambda g p := by
  rcases p with ⟨p,_|_⟩
  · have h : p ≠ 0 := by intro e; exact hp (by rw [e])
    simp only [lambda,zeta,parityM,sublatticeSign,Bool.false_eq_true,↓reduceIte]
    linarith [gamma_lt h]
  · simp only [lambda,zeta,parityM,sublatticeSign,↓reduceIte]
    linarith [(abs_le.mp (gamma_bound p)).1]

end Bilayer.Pole
