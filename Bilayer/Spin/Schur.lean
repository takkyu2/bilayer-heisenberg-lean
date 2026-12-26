module

public import Bilayer.Spin.Trace

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Spin
open Function Translation


/-! # The quadratic form version of the weighted row bound -/

theorem scaled_mul (x y : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    x*y ≤ (b*(x^2/a)+a*(y^2/b))/2 := by
  field_simp
  nlinarith only [sq_nonneg (b*x-a*y)]

variable {I : Type} [Fintype I]

theorem schur (f : I → I → ℂ) (c : I → ℂ) (W : I → ℝ)
    (hf : ∀ k l, ‖f k l‖ = ‖f l k‖) (hw : ∀ k, 0 < W k) :
    (∑ k, ∑ l, conj (c k) * c l * f k l).re ≤
    ∑ k, (∑ l, ‖f k l‖ * W l) * (‖c k‖^2/W k) := by
  let F := fun k l => ‖f k l‖ * W l * (‖c k‖^2/W k)
  have h (k l : I) : (conj (c k)*c l*f k l).re ≤ (F k l+F l k)/2 := by
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,norm_mul,RCLike.norm_conj]
    refine (mul_le_mul_of_nonneg_right
      (scaled_mul ‖c k‖ ‖c l‖ (hw k) (hw l)) (norm_nonneg _)).trans_eq ?_
    dsimp [F]
    rw [hf l k]
    ring
  rw [Complex.re_sum]
  refine le_trans (b:=∑ k, ∑ l, (F k l+F l k)/2) (sum_le_sum fun k _ => ?_) ?_
  · rw [Complex.re_sum]
    exact sum_le_sum fun l _ => h k l
  rw [show (∑ k, ∑ l, (F k l+F l k)/2) =
      ((∑ k, ∑ l, F k l) + ∑ k, ∑ l, F l k)/2 by
        simp only [← sum_div,sum_add_distrib]]
  rw [sum_comm (f:=fun k l => F l k),add_self_div_two]
  exact le_of_eq (sum_congr rfl fun k _ => by rw [sum_mul])

theorem sum_schur {J : Type} (S : Finset J) (f : J → I → I → ℂ)
    (c : I → ℂ) (W : I → ℝ)
    (hf : ∀ j ∈ S, ∀ k l, ‖f j k l‖ = ‖f j l k‖) (hw : ∀ k, 0 < W k)
    {B : ℝ} (h : ∀ k, c k ≠ 0 → ∑ j ∈ S, ∑ l, ‖f j k l‖ * W l ≤ B * W k) :
    ∑ j ∈ S, (∑ k, ∑ l, conj (c k) * c l * f j k l).re ≤
      B * ∑ k, ‖c k‖^2 := by
  refine (sum_le_sum fun j hj => schur (f j) c W (hf j hj) hw).trans ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← sum_mul]
  by_cases he : c k = 0
  · simp [he]
  have hu := hw k
  refine (mul_le_mul_of_nonneg_right (h k he) (by positivity : 0 ≤ ‖c k‖^2 / W k)).trans_eq ?_
  field_simp

end Bilayer.Triplet.Cluster.Spin
