module

public import Bilayer.Quadratic

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Response
open Translation Ward

variable {P : Period} {g : ℝ} {n : ℕ}

/-! # Localization of the excitation form on arbitrary vectors

Complete a real multiplier f to a pair (f,r) of constant length with
r ≥ sup |f|. The second multiplier is then a contraction of the first
in the difference seminorm. Positivity allows its energy to be discarded.
-/

def complement (M x : ℝ) := Real.sqrt (2*M^2-x^2)

theorem complement_sq {M x : ℝ} (hx : |x| ≤ M) :
    x^2 + complement M x ^ 2 = 2*M^2 := by
  have h := sq_le_sq.mpr (hx.trans (le_abs_self _))
  rw [complement, Real.sq_sqrt (by linarith [sq_nonneg M])]
  ring

theorem complement_ge {M x : ℝ} (hx : |x| ≤ M) : M ≤ complement M x := by
  have h := sq_le_sq.mpr (hx.trans (le_abs_self _))
  have hn : 0 ≤ complement M x := Real.sqrt_nonneg _
  nlinarith only [hn,complement_sq hx,h]

theorem complement_diff {M x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    (complement M x - complement M y)^2 ≤ (x-y)^2 := by
  have hp : 0 ≤ M := (abs_nonneg x).trans hx
  rcases hp.eq_or_lt with he|hm
  · have hx₀ : x = 0 := abs_nonpos_iff.mp (hx.trans_eq he.symm)
    have hy₀ : y = 0 := abs_nonpos_iff.mp (hy.trans_eq he.symm)
    simp [hx₀,hy₀]
  have hb : |x+y| ≤ complement M x + complement M y :=
    (abs_add_le _ _).trans (add_le_add (hx.trans (complement_ge hx)) (hy.trans (complement_ge hy)))
  have hr := add_pos (hm.trans_le (complement_ge hx)) (hm.trans_le (complement_ge hy))
  apply sq_le_sq.mpr
  apply (mul_le_mul_iff_left₀ hr).mp
  have he : (complement M x-complement M y)*(complement M x+complement M y) =
      -(x-y)*(x+y) := by nlinarith only [complement_sq hx,complement_sq hy]
  conv_lhs => arg 2; rw [← abs_of_pos hr]
  rw [← abs_mul,he,abs_mul,abs_neg]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

theorem localization (u v : Wave P) (f r : Config P → ℝ) (D : ℝ)
    (h : ∀ σ, f σ ^ 2 + r σ ^ 2 = D) :
    E u (diagonalSpin f v) + E u (diagonalSpin r v) - D * E u v =
      ∑ i : Cells P, ∑ d : Fin 5, P.w d * ∑ σ : Config P,
        -((f σ - f (σ ∘ exchange P i d))^2 + (r σ - r (σ ∘ exchange P i d))^2) / 4 *
          dotRe (v σ) (v (σ ∘ exchange P i d)) := by
  let e := energy P u
  have ho : v = diagonalSpin (fun _ => 1) v := by funext σ; simp [diagonalSpin]
  have ht : residue e v v = residue e (diagonalSpin (fun _ => 1) v)
      (diagonalSpin (fun _ => 1) v) := congrArg₂ (residue e) ho ho
  simp only [E,prodR,L,excitation_residue]
  rw [ht]
  have hc (σ : Config P) : f σ * f σ + r σ * r σ = D := by simpa [sq] using h σ
  simp only [diagonal_pair,one_mul]
  have hsum : (∑ σ, f σ * f σ * dotRe (v σ) (v σ)) +
      (∑ σ, r σ * r σ * dotRe (v σ) (v σ)) = D * ∑ σ, dotRe (v σ) (v σ) := by
    rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun σ _ => by rw [← add_mul,hc]
  rw [show ∀ a b c x y z : ℝ, x + y = D*z →
      (a-e*x)/2 + (b-e*y)/2 - D*((c-e*z)/2) = (a+b-D*c)/2 from
      fun a b c x y z h₀ => by linear_combination -e*h₀ / 2]
  · rw [mul_sum,← sum_add_distrib,← sum_sub_distrib,sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib,sum_div]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_left_comm D,← mul_add,← mul_sub,mul_div_assoc]
    congr 1
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib,sum_div]
    refine sum_congr rfl fun σ _ => ?_
    let τ := σ ∘ exchange P i d
    linear_combination dotRe (v σ) (v τ) * (h σ + h τ) / 4
  · exact hsum

theorem mode_abs (a : Site P → ℝ) (σ : Config P) :
    |mode a σ| ≤ ∑ i, |a i| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, show |spin (σ i)| = 1 by cases σ i <;> norm_num [spin], mul_one]


theorem local_bond (v : Wave P) (a : Site P → ℝ) {i j : Site P} (hij : i ≠ j) (M : ℝ)
    (h : ∀ σ, |mode a σ| ≤ M) :
    let f := mode a
    let r := fun σ => complement M (f σ)
    (∑ σ : Config P, -((f σ-f (σ ∘ Equiv.swap i j))^2 +
        (r σ-r (σ ∘ Equiv.swap i j))^2)/4 * dotRe (v σ) (v (σ ∘ Equiv.swap i j))) ≤
      (a i - a j)^2 * (2 * mass v) := by
  dsimp only
  have hnorm : (∑ σ, ‖v (σ ∘ Equiv.swap i j)‖^2) = mass v :=
    Fintype.sum_equiv (pre (Equiv.swap i j)) _ (fun σ => ‖v σ‖^2) (fun _ => rfl)
  calc
    _ ≤ ∑ σ, (a i-a j)^2 * (‖v σ‖^2 + ‖v (σ ∘ Equiv.swap i j)‖^2) := by
      refine sum_le_sum fun σ _ => (le_abs_self _).trans ?_
      rw [abs_mul,abs_div,abs_neg,abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)),
        abs_of_pos (by norm_num : (0:ℝ)<4)]
      have hc := complement_diff (h σ) (h (σ ∘ Equiv.swap i j))
      have hd : (mode a σ - mode a (σ ∘ Equiv.swap i j))^2 ≤ 4 * (a i - a j)^2 := by
        rw [mode_swap a σ hij,mul_pow]
        cases σ i <;> cases σ j <;> norm_num [spin] <;> nlinarith [sq_nonneg (a i-a j)]
      refine (mul_le_mul (show _ ≤ 2 * (a i-a j)^2 by linarith only [hd,hc])
        (dot_abs _ _) (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    _ = _ := by rw [← mul_sum,sum_add_distrib,hnorm,← mass,two_mul]

theorem local_energy {u : Wave P} (hu : Ground P u) (a : Site P → ℝ)
    (v : Wave P) {M : ℝ} (h : ∑ i, |a i| ≤ M) :
    E u (diagonalSpin (mode a) v) ≤ 2*M^2*E u v +
      (2 * degree P * ∑ i, (a i)^2) * (2 * mass v) := by
  let r := fun σ => complement M (mode a σ)
  have hb (σ : Config P) := (mode_abs a σ).trans h
  have hl := localization u v (mode a) r (2*M^2) (fun σ => complement_sq (hb σ))
  suffices hx : E u (diagonalSpin (mode a) v) + E u (diagonalSpin r v) - 2*M^2*E u v ≤
      bonds P (fun i j => (a i - a j)^2) * (2 * mass v) by
    have he := hx.trans (mul_le_mul_of_nonneg_right (dirichlet_le a)
      (mul_nonneg zero_le_two (mass_nonneg v)))
    linarith only [he,E_nonneg hu (diagonalSpin r v)]
  rw [hl,bonds,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun d _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (local_bond v a (by simp : (i,false) ≠ (i-q P (step P d),true)) M hb) (P.nn _)

theorem source_energy {u : Wave (box n g)} (hu : Ground (box n g) u)
    (hg : 0 ≤ g) (a : Site (box n g) → ℝ) (w : Wave (box n g))
    (hw : mass w ≤ 1/4) {M : ℝ} (h : ∑ i, |a i| ≤ M) :
    E u (B a w) ≤ 2*M^2*E u w + (g+4) * ∑ i, (a i)^2 := by
  rw [B_energy]
  have h₁ := local_energy hu a (turn w) h
  rw [E_turn,turn_mass] at h₁
  refine h₁.trans (add_le_add le_rfl ?_)
  have h₂ := mul_le_mul (degree_bound n hg) hw (mass_nonneg w) (by linarith)
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ ∑ i, (a i)^2 by positivity)
  linarith only [h₃]

end Bilayer.Response
