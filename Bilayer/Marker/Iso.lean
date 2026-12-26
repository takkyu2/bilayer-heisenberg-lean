module

public import Bilayer.Marker.Join

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function


variable {R : Type} [Fintype R] [DecidableEq R]
variable {x y : Poly R} {i j : R} {M : Finset R}

/-! # The auxiliary map uses the same norm when the tensor is invariant -/

@[simp] theorem paint_lift (x : Poly R) : paint (lift x) = lift (paint x) := by
  induction x using induction_on with
  | sum f ih => simp only [map_sum,ih]
  | scale c v ih => simp only [map_smul,ih]
  | basis k =>
    have h : chroma (pad k) = pad (chroma k) := by
      funext a
      cases a <;> simp [chroma_at,pad]
    have he : tint (pad k) = tint k := by simp [tint,Fintype.prod_option,pad]
    rw [lift_ket,paint_ket,paint_ket,h,he,map_smul,lift_ket]

@[simp] theorem reflect_lift (a : Color) (x : Poly R) :
    reflect a (lift x) = lift (reflect a x) := by
  induction x using induction_on with
  | sum f ih => simp only [map_sum,ih]
  | scale c v ih => simp only [map_smul,ih]
  | basis k =>
    have he : signOf a (pad k) = signOf a k := by simp [signOf,Fintype.prod_option,pad]
    rw [lift_ket,reflect_ket,reflect_ket,he,map_smul,lift_ket]

theorem lift_iso (hx : Isotropic x) : Isotropic (lift x) := by
  exact ⟨by rw [paint_lift,hx.1],fun a => by rw [reflect_lift,hx.2]⟩

theorem convert_bound {V : Op R} (h : i ≠ j) (hv : OnPair i j V)
    (hi : Filled i y) (hj : Clear j y) {z B : ℝ} (hz : 0 < z)
    (hk : Isotropic (((2:ℂ)*z^2) • marked i V))
    (ht : total (((2:ℂ)*z^2) • marked i V) ≤ 6*q z * B) :
    total (V y) ≤ B * total y := by
  have h₁ : Isotropic (marked i V) := by
    have hn : (2:ℂ) * z^2 ≠ 0 := by exact_mod_cast (by positivity : 2*z^2 ≠ 0)
    exact ⟨smul_right_injective _ hn ((map_smul _ _ _).symm.trans hk.1),
      fun a => smul_right_injective _ hn ((map_smul _ _ _).symm.trans (hk.2 a))⟩
  apply (marked_bound h hv hi hj (lift_iso h₁)).trans
  refine mul_le_mul_of_nonneg_right ?_ (total_nonneg _)
  rw [total_smul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz,
    Complex.norm_ofNat,q] at ht
  have he : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp at ht
  field_simp
  nlinarith

end Bilayer.Triplet.Cluster.Marker
