module

public import Bilayer.Sweep.Trial

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Range
open Translation Response Bilayer.Order Sweep

variable {P : Period} {n : ℕ} {g : ℝ}

/-! # A basis in which the first sweep is diagonal -/

def phase (b : Bool) : ℂ := if b then 1 else Complex.I

def pm (k : Bool) : ℂ := if k then -1 else 1

def factor (b k σ : Bool) : ℂ := if σ = b then 1 else phase b * pm k

def plane (k : Config P) : Wave P := fun σ => ∏ i, factor i.2 (k i) (σ i)

theorem factor_inner (b k l : Bool) :
    ∑ σ, conj (factor b k σ) * factor b l σ = if k = l then 2 else 0 := by
  cases b <;> cases k <;> cases l <;>
    norm_num [factor,phase,pm,Complex.conj_I]

theorem plane_inner (k l : Config P) :
    pairing (plane k) (plane l) = if k = l then (Fintype.card (Config P) : ℂ) else 0 := by
  unfold pairing plane
  simp only [map_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=fun _ : Site P => Bool)
    (fun i σ => conj (factor i.2 (k i) σ) * factor i.2 (l i) σ)]
  simp only [factor_inner,Fintype.prod_ite_zero,prod_const,card_univ]
  simp [← funext_iff,Config]

open Ward

def trial (f : Config P → ℂ) : Wave P :=
  (Fintype.card (Config P) : ℂ)⁻¹ • ∑ k, f k • plane k

theorem trial_inner (f : Config P → ℂ) (k : Config P) :
    pairing (trial f) (plane k) = conj (f k) := by
  have h : (Fintype.card (Config P) : ℂ) ≠ 0 := by
    let _ : Nonempty (Config P) := ⟨base P⟩
    exact_mod_cast Fintype.card_ne_zero
  simp only [trial,pairing_scale_left,pairing_sum_left,map_inv₀,map_natCast,plane_inner,
    mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  field_simp

theorem trial_avg {f : Config P → ℂ} {A : Op P} (r : Config P → ℂ)
    (s : Config P → Config P) (h : ∀ k, A (plane k) = r k • plane (s k)) :
    pairing (trial f) (A (trial f)) =
      (Fintype.card (Config P) : ℂ)⁻¹ * ∑ k, f k * (r k * conj (f (s k))) := by
  conv_lhs => arg 2; rw [trial,map_smul,map_sum]
  simp only [map_smul,pairing_scale,pairing_sum,h,trial_inner]

theorem trial_mass {f : Config P → ℂ} (h : ∀ k, f k * conj (f k) = 1) :
    mass (trial f) = 1 := by
  have hs := trial_avg (f:=f) (A:=1) (fun _ => 1) id (by simp)
  have hp : (Fintype.card (Config P) : ℂ) ≠ 0 := by
    let _ : Nonempty (Config P) := ⟨base P⟩
    exact_mod_cast Fintype.card_ne_zero
  simpa [pairing_self,h,hp] using hs

end Bilayer.Range
