module

public import Bilayer.Isolated.Correlations

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Isolated
open Translation Response Bilayer.Order

variable {n L : ℕ} {P : Period} {X : Type} [Fintype X]

/-! # The layer average is taken before squaring -/

theorem product_sum {A : Type} [Fintype A] (p f k : A → ℝ) (r s : ℝ)
    (hm : ∑ i, p i = 1) (hf : ∑ i, p i * f i = 0) (hk : ∑ i, p i * k i = 0) :
    (∑ v : A × A, (p v.1 * p v.2) * ((r*(f v.1 - f v.2)) * (s*(k v.1 - k v.2)))) =
      2*r*s * ∑ i, p i * (f i * k i) := by
  rw [Fintype.sum_prod_type]
  calc
    _ = (∑ i, ∑ j, (r*s) * ((p i * (f i*k i)) * p j + p i * (p j * (f j*k j)) -
        (p i*f i)*(p j*k j) - (p i*k i)*(p j*f j))) := by
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
      ring
    _ = _ := by
      simp only [← mul_sum,sum_sub_distrib,sum_add_distrib,hm,hf,hk,
        mul_one,mul_zero,sub_zero,← sum_mul]
      ring

theorem stagger_eq (σ τ : Config (plane n)) (x : Cell) :
    stagger (box n 0) (combine σ τ) x =
      XY.Square.stagger x *
        (spin (σ (index n (wrap n x))) - spin (τ (index n (wrap n x)))) := by
  let i := index n (wrap n x)
  have h (b : Bool) : twoPlanes n (i,b) = (q (box n 0) x,i.2 ^^ b) := by
    rw [twoPlanes_apply]
    simp only [i,pos_index]
    rfl
  rw [← sign_project n x]
  change spin (combine σ τ (q (box n 0) x,false)) - spin (combine σ τ (q (box n 0) x,true)) =
    sublatticeSign i.2 * (spin (σ i) - spin (τ i))
  have h₀ := combine_apply σ τ i false
  have h₁ := combine_apply σ τ i true
  rw [h] at h₀ h₁
  cases hi : i.2 <;> simp [hi,sublatticeSign] at h₀ h₁ ⊢ <;> rw [h₀,h₁]

theorem double_sum [Active P] (u : Wave P) (hu : Ground P u) (i j : Site P)
    (r s : ℝ) :
    (∑ v : Config P × Config P, (‖u v.1‖^2 * ‖u v.2‖^2) *
      ((r*(spin (v.1 i) - spin (v.2 i))) * (s*(spin (v.1 j) - spin (v.2 j))))) =
      2*r*s * (4*C u i j) := by
  let p (σ : Config P) := ‖u σ‖^2
  let f (k : Site P) (σ : Config P) := spin (σ k)
  have hm : ∑ σ, p σ = 1 := by
    refine Eq.trans ?_ hu.1
    unfold mass
    refine @Fintype.sum_equiv _ _ ℝ ?_ ?_ _ (Equiv.refl (Config P)) _ _ ?_
    intro σ; rfl
  have hf (k) : ∑ σ, p σ * f k σ = 0 := by
    refine Eq.trans ?_ (mean_zero hu k)
    unfold mean
    refine @Fintype.sum_equiv _ _ ℝ ?_ ?_ _ (Equiv.refl (Config P)) _ _ ?_
    intro σ; rfl
  refine (product_sum p (f i) (f j) r s hm (hf i) (hf j)).trans ?_
  rw [C_eq,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  congr 1
  refine @Fintype.sum_equiv _ _ ℝ ?_ ?_ _ (Equiv.refl (Config P)) _ _ ?_
  intro σ; rfl

end Bilayer.Isolated
