module

public import Bilayer.Dynamic.EdgeForms

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Finite identities for the second and third spatial moments -/

variable {u : Wave P}

theorem sum_flow (hu : Ground P u) (i : Site P) :
    ((2:ℝ):ℂ) • L u (X i u) = ∑ d, (P.w d:ℂ) • current i (nbr i d) u := by
  simp only [Complex.ofReal_ofNat,double_L hu,derive_X,
    LinearMap.sum_apply,LinearMap.smul_apply]

theorem sum_deriv (hu : Ground P u) (i : Site P) :
    ((4:ℝ):ℂ) • L u (L u (X i u)) = ∑ d, (P.w d:ℂ) • deriv (current i (nbr i d)) u := by
  rw [show ((4:ℝ):ℂ) = 2 * ((2:ℝ):ℂ) by norm_num,mul_smul,← L_scale,sum_flow hu]
  simp only [L,Matrix.mulVec_sum,Matrix.mulVec_smul,smul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [smul_comm,← double_L hu]
  rfl

theorem measure_two (hu : Ground P u) {z : ℂ} (hz : ‖z‖ = 1) (hv : aligned z u)
    (i k : Site P) :
    48 * data u i k 2 = fromSite i (fun j =>
      fromSite k (fun l => pairForm (oneD u) (twoD u) i j k l)) := by
  have he : 48 * data u i k 2 =
      3 * prodR (((2:ℝ):ℂ) • L u (X i u)) (((2:ℝ):ℂ) • L u (X k u)) := by
    rw [data_two,scale_left,prodR_scale]; ring
  rw [he,sum_flow hu,sum_flow hu]
  rw [sum_prodR]
  simp only [scale_left,prodR_sum,prodR_scale,fromSite,mul_sum]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  rw [← calc_pair hz hv hu.1 (nbr_ne i d) (nbr_ne k e)]
  ring

theorem measure_three (hu : Ground P u) {z : ℂ} (hz : ‖z‖ = 1) (hv : aligned z u)
    (i k : Site P) :
    96 * data u i k 3 = fromSite i (fun j =>
      fromSite k (fun l => fromSite l (outForm (oneD u) (twoD u) i j k l) -
        fromSite k (inForm (oneD u) (twoD u) i j k l))) := by
  have he : 96 * data u i k 3 =
      3 * prodR (((2:ℝ):ℂ) • L u (X i u)) (((4:ℝ):ℂ) • L u (L u (X k u))) := by
    rw [data_three,scale_left,prodR_scale]; ring
  rw [he,sum_flow hu,sum_deriv hu]
  unfold fromSite
  rw [sum_prodR]
  simp only [scale_left,prodR_sum,prodR_scale,mul_sum]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  have ht := flow_deriv hz hv (nbr_ne i d) (nbr_ne k e)
  unfold fromSite at ht
  rw [← ht]
  ring

end Bilayer.Dynamic
