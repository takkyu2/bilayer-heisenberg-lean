module

public import Bilayer.Angles

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Response
open Translation Ward

variable {P : Period} {g : ℝ} {n : ℕ}

/-! # Kubo normalization, doubled density channels and the number of spins -/

theorem Z_place {F : Finset Cell} (hi : Set.InjOn (q P) F) (f : Cell → ℝ)
    (u : Wave P) (σ : Config P) :
    Z (flat P (place P F f)) u σ = ∑ x ∈ F, ∑ b : Bool,
      (f x : ℂ) * u (flip P [(x,b)] σ) := by
  simp only [Z,Fintype.sum_prod_type,flat,flip_single,project]
  exact place_sum hi f (fun r z => ∑ b : Bool, (z : ℂ) * u (toggle (r,b) σ)) (by simp)

theorem phase_decompose (a : Bool) (p : ℝ) (x : Cell) (b : Bool) :
    Complex.exp (Complex.I * ↑(p * phase (axis a) x b)) =
      (cosine a p x : ℂ) + (sine a p x : ℂ) * Complex.I := by
  rw [mul_comm,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  rfl

theorem density_components {m : ℕ} (hi : Set.InjOn (q P) (square m))
    (a : Bool) (p : ℝ) (u : Wave P) :
    let X := Z (flat P (place P (square m) (cosine a p))) u
    let Y := Z (flat P (place P (square m) (sine a p))) u
    let v := density P u (axis a) p m
    let w := density P u (axis a) (-p) m
    v+w = X ∧ v-w = Complex.I • Y := by
  have he (x : Cell) : cosine a (-p) x = cosine a p x := by simp [cosine,angle]
  have hs (x : Cell) : sine a (-p) x = -sine a p x := by simp [sine,angle]
  dsimp only
  constructor <;> funext σ <;>
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Z_place hi,density,
      phase_decompose,he,hs,Complex.ofReal_neg,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  all_goals
    refine sum_congr rfl fun x _ => sum_congr rfl fun b _ => ?_
    ring

theorem spectral_para (u v w : Wave P) (ν : ℝ) :
    spectral P u (v+w) ν + spectral P u (v-w) ν =
      2 * (spectral P u v ν + spectral P u w ν) := by
  set M := excitation P u
  let R := M * (M^2 + ((ν:ℂ)^2) • (1 : Operator P))⁻¹
  change prodR (v+w) (R *ᵥ (v+w)) + prodR (v-w) (R *ᵥ (v-w)) =
    2 * (prodR v (R *ᵥ v) + prodR w (R *ᵥ w))
  simp only [Matrix.mulVec_add,Matrix.mulVec_sub,add_left,sub_left,add_right,sub_right]
  ring

theorem spectral_I (u v : Wave P) (ν : ℝ) :
    spectral P u (Complex.I • v) ν = spectral P u v ν := by
  let M := excitation P u
  let R := M * (M^2 + ((ν:ℂ)^2) • (1 : Operator P))⁻¹
  change prodR (Complex.I • v) (R *ᵥ (Complex.I • v)) = prodR v (R *ᵥ v)
  rw [Matrix.mulVec_smul,scale_both,Complex.norm_I,one_pow,one_mul]

theorem optical_channels {m : ℕ} (hi : Set.InjOn (q P) (square m))
    (a : Bool) {p : ℝ} (hp : 0 < p) (u : Wave P) (ν : ℝ) :
    let X := Z (flat P (place P (square m) (cosine a p))) u
    let Y := Z (flat P (place P (square m) (sine a p))) u
    ν^2 * (spectral P u X ν + spectral P u Y ν) =
      4 * (square m).card * p^2 * response P u (axis a) ν p m := by
  obtain ⟨h₁,h₂⟩ := density_components hi a p u
  have hx := spectral_para u (density P u (axis a) p m) (density P u (axis a) (-p) m) ν
  rw [h₁,h₂,spectral_I] at hx
  have hn : 0 < ((square m).card : ℝ) := by exact_mod_cast card_pos.mpr (square_nonempty m)
  dsimp only
  rw [hx,response]
  field_simp
  ring

end Bilayer.Response
