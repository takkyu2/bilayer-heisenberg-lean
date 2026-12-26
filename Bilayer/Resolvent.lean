module

public import Bilayer.Trial

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Response
open Translation Ward

variable {P : Period} {g : ℝ} {n : ℕ}

open RP

/-! # A positive-frequency Ward inequality

The low-frequency trial y and the remainder z are determined by
v = y + Lz and Ly = ν²z. Both identities include the kernel of L.
No finite-volume inverse at zero frequency is used.
-/

variable {ν : ℝ}

theorem resolve {u : Wave P} (hu : Ground P u) (hν : 0 < ν) (v : Wave P) :
    ∃ y z : Wave P, v = y + L u z ∧ L u y = ((ν^2:ℝ) : ℂ) • z ∧
      spectral P u v ν = prodR v z := by
  obtain ⟨U,ε,_,he⟩ := spectral_basis hu
  let Q := diagIn U (fun i => ε i / (ε i ^ 2 + ν ^ 2))
  let z := Q *ᵥ v
  have eq : excitation P u ^ 2 * Q + ((ν^2:ℝ) : ℂ) • Q = excitation P u := by
    rw [show ((ν^2:ℝ) : ℂ) • Q = (((ν^2:ℝ) : ℂ) • (1 : Operator P)) * Q by
      rw [Matrix.smul_mul,Matrix.one_mul], ← Matrix.add_mul, he, ← diagIn_const,diagIn_pow,
      diagIn_add]
    dsimp only [Q]
    rw [diagIn_mul]
    congr 1
    funext i
    exact mul_div_cancel₀ _ (by positivity)
  refine ⟨v-L u z,z,(sub_add_cancel _ _).symm,?_,?_⟩
  · rw [L_sub,sub_eq_iff_eq_add']
    have hh := congrArg (fun A => Matrix.mulVec A v) eq
    simp only [Matrix.add_mulVec,Matrix.smul_mulVec,← Matrix.mulVec_mulVec] at hh
    simpa only [L,z,sq,← Matrix.mulVec_mulVec] using hh.symm
  · unfold spectral
    simp only [he,diagIn_resolvent U ε hν.ne']
    rfl

theorem low_high {u : Wave P} (hu : Ground P u) (hν : 0 < ν) (v : Wave P) :
    ∃ y z : Wave P, v = y + L u z ∧ mass y ≤ mass v ∧
      E u y + ν^2 * E u z = ν^2 * spectral P u v ν := by
  obtain ⟨y,z,hv,hy,hs⟩ := resolve hu hν v
  refine ⟨y,z,hv,?_,?_⟩
  · have he : prodR y (L u z) = ν^2 * mass z := by
      rw [L_symm,hy,scale_left,prodR_self]
    rw [hv,← prodR_self (y + _),add_left,add_right,add_right,prodR_comm (L u z) y,
      he, prodR_self,prodR_self]
    linarith only [mass_nonneg (L u z),mul_nonneg (sq_nonneg ν) (mass_nonneg z)]
  · rw [hs,hv,add_left,prodR_comm (L u z),E,hy,prodR_scale,E,mul_add]

theorem high_bound {u : Wave P} (hu : Ground P u) (hν : 0 < ν) (x z : Wave P) (s : ℝ) :
    s * prodR x (L u z) ≤ ν^2 * E u z + (s^2 / (4 * ν^2)) * E u x := by
  have h := E_nonneg hu (((s/(2*ν):ℝ) : ℂ) • x - (ν:ℂ) • z)
  rw [E_sub,E_real,E_real,L_scale,scale_left,prodR_scale] at h
  rw [div_pow,mul_pow] at h
  have he : 2 * (s/(2*ν) * (ν * prodR x (L u z))) = s * prodR x (L u z) := by
    field_simp
  rw [he] at h
  linarith only [h]

theorem positive_frequency {u : Wave (box n g)} (hu : Ground (box n g) u)
    {d : Link (box n g) → ℝ} {a : Site (box n g) → ℝ}
    (ha : Drives (box n g) d a) (w v : Wave (box n g)) (s : ℝ)
    (hν : 0 < ν) {h : ℝ} (hh : 0 < h) :
    s * prodR (B a w) v ≤ ν^2 * spectral (box n g) u v ν +
      E u w / h^2 + s^2 * price (P:=box n g) d * (mass w + h^2 * mass v) +
      (s^2 / (4 * ν^2)) * E u (B a w) := by
  obtain ⟨y,z,hv,hy,hs⟩ := low_high hu hν v
  have h₁ := transverse hu ha w y s hh
  have h₂ := high_bound hu hν (B a w) z s
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (sq_nonneg h))
    (mul_nonneg (sq_nonneg s) (price_nonneg (box n g) d))
  conv_lhs => rw [hv,add_right,mul_add]
  linarith only [h₁,h₂,hm,hs]

end Bilayer.Response
