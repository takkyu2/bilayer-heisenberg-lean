module

public import Bilayer.Dynamic.Modes

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Real Fourier inversion for all energy moments -/

def data (u : Wave P) (i j : Site P) (k : ℕ) :=
  prodR (X i u) ((excitation P u ^ k) *ᵥ (X j u)) / 4

theorem data_zero (u : Wave P) (i j : Site P) : data u i j 0 = C u i j := by
  rw [data,pow_zero,Matrix.one_mulVec,X_adj]; rfl

theorem data_two (u : Wave P) (i j : Site P) :
    data u i j 2 = prodR (L u (X i u)) (L u (X j u)) / 4 := by
  rw [data,pow_two,← Matrix.mulVec_mulVec,← L_symm]; rfl

theorem data_three (u : Wave P) (i j : Site P) :
    data u i j 3 = prodR (L u (X i u)) (L u (L u (X j u))) / 4 := by
  rw [data,pow_succ',pow_two,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← L_symm]; rfl

theorem wave_eq (u : Wave P) (f : Site P → ℝ) :
    wave f u = ∑ i, (f i:ℂ) • (X i u) := by
  funext σ
  simp [wave,diagonalSpin,mode,X_apply,Finset.sum_apply (M:=fun _ : Config P => ℂ),
    sum_mul,mul_assoc]

theorem probe_eq (u : Wave (box n g)) (f : Site (box n g) → ℝ) (k : ℕ) :
    probe u f k = 4 * ∑ i, ∑ j, data u i j k * (f i*f j) := by
  change prodR (wave f u) ((excitation _ u ^ k) *ᵥ wave f u) = _
  rw [wave_eq,Matrix.mulVec_sum,sum_prodR]
  simp only [mul_sum,prodR_sum,Matrix.mulVec_smul,scale_left,prodR_scale,data]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem fourier (u : Wave (box n g)) (p : Mode n) (k : ℕ) :
    densityAt u p k =
      (∑ i : Mode n, ∑ j : Mode n, data u i j k * kernel p i j) / vol (box n g) := by
  erw [densityAt,probe_eq,probe_eq]
  change (4*(∑ i : Mode n, ∑ j : Mode n, data u i j k * (ar p i*ar p j)) +
      4*(∑ i : Mode n, ∑ j : Mode n, data u i j k * (ai p i*ai p j))) / (4*vol (box n g)) = _
  simp only [kernel,mul_add,sum_add_distrib]
  field_simp [(vol_pos (box n g)).ne']

theorem peel_flip (u : Wave (box n g)) (w : Mode n → ℝ) (h : ∀ p, w (flipM p) = w p)
    (k : ℕ) :
    ∑ p, w p * spectrum u p k = ∑ p, w p * densityAt u p k := by
  have he : (∑ p, w p * densityAt u (flipM p) k) = ∑ p, w p * densityAt u p k := by
    refine Fintype.sum_equiv flip_inv.toPerm _ _ fun p => ?_
    simp only [Function.Involutive.coe_toPerm,h]
  simp only [spectrum,← mul_div_assoc,← sum_div,mul_add,sum_add_distrib,he]
  ring

end Bilayer.Dynamic
