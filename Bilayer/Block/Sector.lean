module

public import Bilayer.Dynamic.Overlap
public import Bilayer.OpticalGap

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Compress a permutation Hamiltonian to zero magnetization

The auxiliary period only supplies a set of even cardinality. No assumption is
made on its interactions. The raising and lowering operators are those of the
same Pauli representation as the physical box. -/

abbrev Mat (P : Period) := Matrix (Config P) (Config P) ℂ

def Covariant (A : Mat P) :=
  (∀ m v, A *ᵥ component m v = component m (A *ᵥ v)) ∧
  (∀ b v, A *ᵥ jump b v = jump b (A *ᵥ v))

def PositiveAtZero (A : Mat P) :=
  ∀ v : Wave P, Sector 0 v → 0 ≤ (pairing v (A *ᵥ v)).re

variable {A : Mat P} {v : Wave P} {e : ℝ}

theorem sector_eigen (hs : Covariant A) (hp : PositiveAtZero A)
    {m : ℤ} (hm : Sector m v) (hv : v ≠ 0) (he : A *ᵥ v = (e:ℂ) • v) : 0 ≤ e := by
  induction m using Int.induction_on generalizing v with
  | zero =>
    have h := hp v hm
    rw [he,pairing_scale,pairing_self,← Complex.ofReal_mul,Complex.ofReal_re] at h
    have h₀ : 0 < mass v := (mass_nonneg v).lt_of_ne fun h => hv (mass_zero h.symm)
    exact nonneg_of_mul_nonneg_left h h₀
  | succ i ih =>
    have ht := hm.jump false
    rw [show (i:ℤ)+1+delta false=(i:ℤ) by simp [delta]] at ht
    exact ih ht (fun h => hv (hm.zero_of_lower (by omega) h)) (by rw [hs.2,he,jump_scalar])
  | pred i ih =>
    have ht := hm.jump true
    rw [show -(i:ℤ)-1+delta true= -(i:ℤ) by simp [delta]] at ht
    exact ih ht (fun h => hv (hm.zero_of_raise (by omega) h)) (by rw [hs.2,he,jump_scalar])

theorem eigen_nonneg (hs : Covariant A) (hp : PositiveAtZero A)
    (hv : v ≠ 0) (he : A *ᵥ v = (e:ℂ) • v) : 0 ≤ e := by
  obtain ⟨σ,hσ⟩ := Function.ne_iff.mp hv
  refine sector_eigen hs hp (component_sector (charge σ) v) ?_ ?_
  · intro h
    exact hσ (by simpa only [component,ite_true] using congrFun h σ)
  · rw [hs.1,he]
    ext τ
    simp [component]

theorem sector_positive (hA : A.IsHermitian) (hs : Covariant A)
    (hp : PositiveAtZero A) (v : Wave P) : 0 ≤ (pairing v (A *ᵥ v)).re := by
  let U := hA.eigenvectorUnitary
  let E := hA.eigenvalues
  have he : A = diagIn U E := hA.spectral_theorem
  rw [he,diagIn_quadratic]
  apply sum_nonneg
  intro i _
  obtain ⟨hw,hw'⟩ := col_eigen U E i
  rw [← he] at hw'
  exact mul_nonneg (eigen_nonneg hs hp hw hw') (sq_nonneg _)

end Bilayer.Block
