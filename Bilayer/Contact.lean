module

public import Bilayer.Average

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Response
open Translation Ward

variable {P : Period} {g : ℝ} {n : ℕ}

/-! # The staggered transverse spin and the density commutator -/

def Supported (a : Site P → ℝ) (D : Finset (Cells P)) : Prop :=
  ∀ i, a i ≠ 0 → i.1 ∈ D

variable {D : Finset (Cells P)} {a b : Site P → ℝ} {f : Config P → ℝ}

theorem commutes_B (hf : Away P f D) (ha : Supported a D) (u : Wave P) :
    B a (diagonalSpin f u) = diagonalSpin f (B a u) := by
  funext σ
  simp only [B,diagonalSpin,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : a i = 0
  · simp [hi]
  rw [hf i (ha i hi)]
  ring

theorem commutes_Z (hf : Away P f D) (hb : Supported b D) (u : Wave P) :
    Z b (diagonalSpin f u) = diagonalSpin f (Z b u) := by
  funext σ
  simp only [Z,diagonalSpin,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : b i = 0
  · simp [hi]
  rw [hf i (hb i hi)]
  ring

theorem B_skew (a : Site P → ℝ) (v w : Wave P) :
    prodR (B a v) w = -prodR v (B a w) := by
  simp only [prodR,pairing,B,map_sum,sum_mul,mul_sum,Complex.re_sum,← sum_neg_distrib]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => Fintype.sum_equiv (toggleEquiv i) _ _ fun σ => ?_
  have h : spin (toggle i σ i) = -spin (σ i) := by
    rw [toggle_at]; cases σ i <;> simp [spin]
  simp only [toggleEquiv,Equiv.coe_fn_mk,toggle_twice,h,map_mul,map_neg,Complex.conj_ofReal,
    Complex.ofReal_neg,← Complex.neg_re]
  congr 1
  ring

theorem Z_self (b : Site P → ℝ) (v w : Wave P) :
    prodR (Z b v) w = prodR v (Z b w) := by
  simp only [prodR,pairing,Z,map_sum,sum_mul,mul_sum,Complex.re_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => Fintype.sum_equiv (toggleEquiv i) _ _ fun σ => ?_
  simp only [toggleEquiv,Equiv.coe_fn_mk,toggle_twice,map_mul,Complex.conj_ofReal]
  congr 1
  ring

theorem ZB (a b : Site P → ℝ) (u : Wave P) :
    Z b (B a u) - B a (Z b u) =
      (2:ℂ) • diagonalSpin (mode (fun i => a i * b i)) u := by
  funext σ
  simp only [Pi.sub_apply,Z,B,Pi.smul_apply,smul_eq_mul,diagonalSpin,mode,
    Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum]
  conv_lhs => arg 1; rw [sum_comm]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib,sum_eq_single i]
  · have h : spin (toggle i σ i) = -spin (σ i) := by
      rw [toggle_at]; cases σ i <;> simp [spin]
    rw [toggle_twice,h,Complex.ofReal_neg]
    ring
  · intro j _ hj
    rw [toggle_other σ hj.symm,toggle_commute]
    ring
  · simp

theorem prodR_mean (u : Wave P) (f : Config P → ℝ) (a : Site P → ℝ) :
    prodR (diagonalSpin f u) (diagonalSpin (mode a) u) = ∑ i, a i * atSite u f i := by
  have he : diagonalSpin f (diagonalSpin (mode a) u) =
      diagonalSpin (fun σ => f σ * mode a σ) u := by
    funext σ; simp [diagonalSpin,mul_assoc]
  rw [← diag_symm,he,prodR_comm,diag_expect]
  simp only [mode,mul_sum,sum_mul,atSite]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem contact (hf : Away P f D) (ha : Supported a D) (hb : Supported b D) (u : Wave P) :
    prodR (B a (diagonalSpin f u)) (Z b u) = ∑ i, a i * b i * atSite u f i := by
  have he : prodR (B a (diagonalSpin f u)) (Z b u) =
      prodR (diagonalSpin f u) (Z b (B a u)) := by
    rw [commutes_B hf ha,← diag_symm,← commutes_Z hf hb,← Z_self,prodR_comm]
  have h := congrArg (prodR (diagonalSpin f u)) (ZB a b u)
  change prodR _ (_-_) = prodR _ ((2:ℂ) • _) at h
  rw [sub_right,← he,← Complex.ofReal_ofNat,prodR_scale,prodR_mean] at h
  linarith only [h,B_skew a (diagonalSpin f u) (Z b u)]


theorem Z_mass (u : Wave P) (hu : mass u = 1) (b : Site P → ℝ) :
    mass (Z b u) ≤ (∑ i, |b i|)^2 := by
  have ht (i : Site P) : ∑ σ, ‖u (toggle i σ)‖ ^ 2 = 1 :=
    (Equiv.sum_comp (toggleEquiv i) (fun σ => ‖u σ‖ ^ 2)).trans hu
  calc
    _ ≤ ∑ σ, (∑ i, |b i|) * ∑ i, |b i| * ‖u (toggle i σ)‖^2 := by
      refine sum_le_sum fun σ _ => ?_
      have h : ‖Z b u σ‖ ≤ ∑ i, |b i| * ‖u (toggle i σ)‖ := by
        unfold Z
        refine (norm_sum_le _ _).trans ?_
        simp
      refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
      exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => abs_nonneg _)
        (fun _ _ => by positivity) (fun _ _ => by apply le_of_eq; ring)
    _ = _ := by
      rw [← mul_sum, sum_comm]
      simp only [← mul_sum,ht,mul_one]
      ring

end Bilayer.Response
