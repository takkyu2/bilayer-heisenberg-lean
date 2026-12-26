module

public import Bilayer.Channels

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Response
open Translation Ward

variable {P : Period} {g : ℝ} {n : ℕ}

open RP

/-! # The finite-window optical lower bound -/

variable {a : Bool} {ν p h : ℝ}

theorem axis_bound (hn : 0 < n) (hg : 0 ≤ g) {u : Wave (box n g)} (hu : Ground (box n g) u)
    {F : Finset Cell} (hi : Set.InjOn (q (box n g)) F) (a : Bool)
    {f : Config (box n g) → ℝ}
    (hf : Away (box n g) f ((spanSet F (unit a)).image (q (box n g))))
    (hw : mass (diagonalSpin f u) ≤ 1/4) (he : E u (diagonalSpin f u) ≤ h^4)
    {x y : Cell → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (s : ℝ) (hν : 0 < ν) (hh : 0 < h) :
    let P := box n g
    let X := place P F x
    let Y := place P F y
    let A := diff (q P (unit a)) Y
    let N : ℝ := F.card
    s * (4 * ∑ r, A r * X r * mark u f r) ≤
      ν^2 * spectral P u (Z (flat P X) u) ν + h^2 +
      s^2 * (∑ r, Y r ^ 2) * (1/4 + h^2 * (2*N)^2) +
      s^2 / (4*ν^2) * (2*(4*N)^2*h^4 + (g+4) * (2 * ∑ r, A r ^ 2)) := by
  let P := box n g
  let X := place P F x
  let Y := place P F y
  let A := diff (q P (unit a)) Y
  let N : ℝ := F.card
  have hm : ∑ i, |alt P A i| ≤ 4 * N := by
    rw [alt_abs]
    have hd := diff_abs (q P (unit a)) Y
    have h₁ : ∑ r, |Y r| ≤ N := place_abs hi hy
    dsimp only [A]
    linarith only [h₁,hd]
  have hb : mass (Z (flat P X) u) ≤ (2*N)^2 := by
    refine (Z_mass _ hu.1 _).trans ?_
    rw [flat_abs]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (place_abs hi hx)
      zero_le_two) 2
  have ha := source_energy hu hg (alt P A) (diagonalSpin f u) hw hm
  rw [alt_sq] at ha
  have h₁ := positive_frequency hu (axis_work hn a Y) (diagonalSpin f u)
    (Z (flat P X) u) s hν hh
  rw [axis_price hn,alt_contact _ A X u f hf (supported_diff _ y F _) (supported_place _ x F _)] at h₁
  refine h₁.trans (add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_)
  · rw [div_le_iff₀ (by positivity)]
    exact he.trans_eq (by ring)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add hw (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  · exact mul_le_mul_of_nonneg_left
      (ha.trans (add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) le_rfl))
      (by positivity)


/-- Quantities with temporary cutoff h. Both error terms are explicit. -/
def rhs (g ν p s h N M r : ℝ) :=
  4 * N * p^2 * r + 2*h^2 + s^2*N*(1/4 + h^2*(2*N)^2) +
    s^2 / (4*ν^2) * (4*(4*N)^2*h^4 + 4*(g+4)*(N-M*Real.cos p))

private theorem combine {g ν p s h N M r x y x' y' X Y J K A B : ℝ}
    (cx : s * (4*x) ≤ ν^2*X + h^2 + s^2*J*(1/4 + h^2*(2*N)^2) +
      s^2/(4*ν^2)*(2*(4*N)^2*h^4 + (g+4)*(2*A)))
    (cy : -s * (4*y) ≤ ν^2*Y + h^2 + (-s)^2*K*(1/4 + h^2*(2*N)^2) +
      (-s)^2/(4*ν^2)*(2*(4*N)^2*h^4 + (g+4)*(2*B)))
    (hc : x-y = Real.sin p * x') (hm : y' ≤ x') (hs : 0 ≤ s) (hp : 0 ≤ Real.sin p)
    (hr : ν^2*(X+Y) = 4*N*p^2*r) (hj : K+J=N) (ha : B+A = 2*(N-M*Real.cos p)) :
    4*s*Real.sin p*y' ≤ rhs g ν p s h N M r := by
  apply (mul_le_mul_of_nonneg_left hm (show 0 ≤ 4*s*Real.sin p by positivity)).trans
  unfold rhs
  linear_combination cx + cy - 4*s*hc + hr + s^2*(1/4+h^2*(2*N)^2)*hj +
    s^2/(4*ν^2)*(g+4)*2*ha

theorem finite_bound (hn : 0 < n) (hg : 0 ≤ g) {u : Wave (box n g)}
    (hu : Ground (box n g) u) {m : ℕ}
    (hi : Set.InjOn (q (box n g)) (spanSet (square m) (unit a)))
    {f : Config (box n g) → ℝ}
    (hf : Away (box n g) f ((spanSet (square m) (unit a)).image (q (box n g))))
    (hw : mass (diagonalSpin f u) ≤ 1/4) (he : E u (diagonalSpin f u) ≤ h^4)
    {b : ℝ} (hc : ∀ x ∈ spanSet (square m) (unit a),
      b ≤ mark u f (q (box n g) x))
    {s : ℝ} (hs : 0 ≤ s) (hp : 0 < p) (hp' : 0 ≤ Real.sin p) (hν : 0 < ν) (hh : 0 < h) :
    4*s*Real.sin p*((common (square m) (unit a)).card * b) ≤
      rhs g ν p s h (square m).card (common (square m) (unit a)).card
        (response (box n g) u (axis a) ν p m) := by
  have h₁ : ∀ x, |cosine a p x| ≤ 1 := fun _ => Real.abs_cos_le_one _
  have h₂ : ∀ x, |sine a p x| ≤ 1 := fun _ => Real.abs_sin_le_one _
  have cx := axis_bound hn hg hu (hi.mono span_left) a hf hw he h₁ h₂ s hν hh
  have cy := axis_bound hn hg hu (hi.mono span_left) a hf hw he h₂ h₁ (-s) hν hh
  have hm : ((common (square m) (unit a)).card : ℝ) * b ≤
      ∑ x ∈ common (square m) (unit a), mark u f (q (box n g) x) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun x hx => hc x (span_left (mem_inter.mp hx).2)
  exact combine cx cy (quadrature_contact hi p (mark u f)) hm hs hp'
    (optical_channels (hi.mono span_left) a hp u ν)
    (quadrature_sq (hi.mono span_left) a p) (quadrature_energy hi p)

end Bilayer.Response
